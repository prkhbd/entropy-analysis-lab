
#include <iostream>
#include <fstream>
#include <string>
#include <map>
#include <vector>
#include <cmath>
#include <algorithm>
#include <locale>
#include <codecvt>
#include <iomanip>
#include <random>
#include <numeric>
#include <unordered_set>
using namespace std;
const wstring ALPHABET = L"абвгдежзийклмнопрстуфхцчшщьыэюя ";
const int M_FULL  = 32;
const int M_NOSPACE = 31;
void checkFileExists(const string& filename) {
    ifstream f(filename, ios::binary | ios::ate);
    if (!f) {
        cout << "ПОМИЛКА: не вдалося відкрити файл '" << filename << "'\n";
        exit(1);
    }
    auto sz = f.tellg();
    cout << "Файл: " << filename << "  розмір: " << sz << " байт\n";
}
void checkTextLength(const wstring& text) {
    const long long MIN_CHARS = 500000;
    long long len = (long long)text.size();
    if (len < MIN_CHARS) {
        cout << "ПОМИЛКА: після фільтрації текст замалий ("
             << len << " символів < " << MIN_CHARS
             << "). Потрібен файл щонайменше 1 МБ.\n";
        exit(1);
    }
    cout << "Довжина після препроцесингу: " << len << " символів  ✓\n";
}
wstring readFile(const string& filename) {
    wifstream fin(filename);
    fin.imbue(locale(locale(), new codecvt_utf8<wchar_t>));
    if (!fin) { wcerr << L"Помилка відкриття\n"; exit(1); }
    wstring text, line;
    while (getline(fin, line)) text += line + L" ";
    return text;
}
bool isAllowed(wchar_t c) {
    return ALPHABET.find(c) != wstring::npos;
}
wstring preprocess(const wstring& raw) {
    wstring res;
    bool lastSpace = false;
    for (wchar_t c : raw) {
        c = towlower(c);
        if (c == L'ё') c = L'е';
        if (c == L'ъ') c = L'ь';
        if (isAllowed(c) && c != L' ') {
            res += c;
            lastSpace = false;
        } else {
            if (!lastSpace && !res.empty()) {
                res += L' ';
                lastSpace = true;
            }
        }
    }
    if (!res.empty() && res.back() == L' ') res.pop_back();
    return res;
}
wstring removeSpaces(const wstring& text) {
    wstring res;
    for (wchar_t c : text) if (c != L' ') res += c;
    return res;
}
map<wstring,long long> getFreq(const wstring& text, int n, int step) {
    map<wstring,long long> freq;
    for (int i = 0; i + n <= (int)text.size(); i += step)
        freq[text.substr(i, n)]++;
    return freq;
}
double entropy(const map<wstring,long long>& freq) {
    long long total = 0;
    for (auto& p : freq) total += p.second;
    double H = 0;
    for (auto& p : freq) {
        double pr = (double)p.second / total;
        if (pr > 0) H -= pr * log2(pr);
    }
    return H;
}
double conditionalEntropyFormula(const wstring& text, int n) {
    map<wstring,long long> ngram, prefix;
    long long L = (long long)text.size();
    if (L < n) return 0.0;
    for (long long i = 0; i + n <= L; i++) {
        ngram [text.substr(i, n    )]++;
        prefix[text.substr(i, n - 1)]++;
    }
    prefix[text.substr(L - n + 1, n - 1)]++;
    long long total_ng = L - n + 1;
    long long total_pf = L - n + 2;
    double H = 0;
    for (auto& p : ngram) {
        double p_xy = (double)p.second / total_ng;
        auto it = prefix.find(p.first.substr(0, n - 1));
        if (it != prefix.end() && it->second > 0) {
            double p_x = (double)it->second / total_pf;
            H += p_xy * log2(p_x / p_xy);
        }
    }
    return H;
}
double conditionalEntropyCoolPink(const wstring& text, int n,
                                   int experiments = 50) {
    long long L = (long long)text.size();
    if (L < n + 10) return 0.0;
    mt19937 gen(42);
    uniform_int_distribution<long long> dist(n - 1, L - 1);
    map<wstring, map<wchar_t,int>> contextFreq;
    for (long long i = 0; i + n <= L; i++) {
        wstring ctx  = text.substr(i, n-1);
        wchar_t next = text[i + n - 1];
        contextFreq[ctx][next]++;
    }
    vector<int> tries;
    tries.reserve(experiments);
    for (int e = 0; e < experiments; e++) {
        long long pos = dist(gen);
        wchar_t  real = text[pos];
        wstring  ctx  = text.substr(pos - (n-1), n-1);
        vector<pair<int,wchar_t>> candidates;
        auto it = contextFreq.find(ctx);
        if (it != contextFreq.end()) {
            for (auto& kv : it->second)
                candidates.push_back({kv.second, kv.first});
        }
        {
            unordered_set<wchar_t> seen;
            for (auto& cv : candidates) seen.insert(cv.second);
            for (wchar_t c : ALPHABET)
                if (!seen.count(c)) candidates.push_back({0, c});
        }
        sort(candidates.begin(), candidates.end(),
             [](auto& a, auto& b){ return a.first > b.first; });
        int attempt = 1;
        for (auto& cv : candidates) {
            if (cv.second == real) break;
            attempt++;
        }
        tries.push_back(attempt);
    }
    int M = (int)ALPHABET.size();
    vector<double> q(M + 1, 0.0);
    for (int t : tries) q[t] += 1.0 / experiments;
    double H_upper = 0;
    for (int k = 1; k <= M; k++)
        if (q[k] > 0) H_upper -= q[k] * log2(q[k]);
    if (H_upper < 0) H_upper = 0.0;
    double H_lower = 0;
    for (int k = 1; k < M; k++) {
        double diff = q[k] - q[k+1];
        if (diff > 0) H_lower += diff * log2((double)k);
        if (H_lower < 0) H_lower = 0.0;
    }
    H_lower += q[M] * log2((double)M);
    wcout << L"    [нижня межа=" << H_lower
          << L", верхня межа=" << H_upper << L"]\n";
    return H_upper;
}
vector<pair<wstring,double>> sortedFreqVec(const map<wstring,long long>& freq) {
    long long total = 0;
    for (auto& p : freq) total += p.second;
    vector<pair<wstring,double>> v;
    for (auto& p : freq)
        v.push_back({p.first, (double)p.second / total});
    sort(v.begin(), v.end(), [](auto& a, auto& b){ return a.second > b.second; });
    return v;
}
void saveBigramMatrix(const map<wstring,long long>& freq,
                      const string& filename, bool withSpaces) {
    wofstream fout(filename);
    fout.imbue(locale(locale(), new codecvt_utf8<wchar_t>));
    if (!fout.is_open()) {
        wcerr << L"ПОМИЛКА: не вдалося записати '"
              << wstring(filename.begin(), filename.end()) << L"'\n";
        return;
    }
    fout << fixed << setprecision(6);
    int sz = withSpaces ? M_FULL : M_NOSPACE;
    wstring alpha = ALPHABET.substr(0, sz);
    vector<vector<double>> matrix(sz, vector<double>(sz, 0.0));
    long long total = 0;
    for (auto& p : freq) total += p.second;
    for (auto& p : freq) {
        int i = (int)alpha.find(p.first[0]);
        int j = (int)alpha.find(p.first[1]);
        if (i >= 0 && i < sz && j >= 0 && j < sz)
            matrix[i][j] = (double)p.second / total;
    }
    fout << L"     ";
    for (int j = 0; j < sz; j++)
        fout << setw(10) << alpha[j];
    fout << L"\n";
    for (int i = 0; i < sz; i++) {
        fout << setw(2) << alpha[i] << L"   ";
        for (int j = 0; j < sz; j++)
            fout << setw(10) << matrix[i][j];
        fout << L"\n";
    }
}
void saveBigramList(const map<wstring,long long>& freq,
                    const string& filename) {
    wofstream fout(filename);
    fout.imbue(locale(locale(), new codecvt_utf8<wchar_t>));
    if (!fout.is_open()) {
        wcerr << L"ПОМИЛКА: не вдалося записати '"
              << wstring(filename.begin(), filename.end()) << L"'\n";
        return;
    }
    fout << fixed << setprecision(6);
    auto sorted = sortedFreqVec(freq);
    fout << L"Біграма   Частота\n";
    fout << L"─────────────────\n";
    for (auto& p : sorted)
        fout << setw(4) << p.first << L"   " << p.second << L"\n";
}
void analyze(const wstring& text, bool withSpaces) {
    int curM = withSpaces ? M_FULL : M_NOSPACE;
    double H0 = log2((double)curM);
    wcout << L"\n╔═══════════════════════════════════════════════════╗\n";
    wcout << L"║  " << (withSpaces
        ? L"ТЕКСТ З ПРОБІЛАМИ   (алфавіт m = 32)"
        : L"ТЕКСТ БЕЗ ПРОБІЛІВ  (алфавіт m = 31)")
          << L"  ║\n";
    wcout << L"╚═══════════════════════════════════════════════════╝\n";
    wcout << L"H0 = log2(" << curM << L") = " << H0 << L" біт/символ\n\n";
    auto letters = getFreq(text, 1, 1);
    double H1 = entropy(letters);
    wcout << L"[ Модель 1 — Уніграми ]\n";
    wcout << L"  H1 = " << H1 << L" біт/символ\n";
    wcout << L"  R1 = " << 1.0 - H1/H0 << L"\n\n";
    auto b_ov = getFreq(text, 2, 1);
    double H2_ov = entropy(b_ov) / 2.0;
    wcout << L"[ Модель 2а — Біграми з перекриттям (крок 1) ]\n";
    wcout << L"  H2 = " << H2_ov << L" біт/символ\n";
    wcout << L"  R2 = " << 1.0 - H2_ov/H0 << L"\n\n";
    auto b_no = getFreq(text, 2, 2);
    double H2_no = entropy(b_no) / 2.0;
    wcout << L"[ Модель 2б — Біграми без перекриття (крок 2) ]\n";
    wcout << L"  H2 = " << H2_no << L" біт/символ\n";
    wcout << L"  R2 = " << 1.0 - H2_no/H0 << L"\n\n";
    wcout << L"[ Модель 3а — Умовна ентропія H^(n), пряма формула ]\n";
    for (int n : {10, 20, 30}) {
        double Hn = conditionalEntropyFormula(text, n);
        wcout << L"  H^(" << n << L") = " << Hn
              << L"  |  R(" << n << L") = " << 1.0 - Hn/H0 << L"\n";
    }
    wcout << L"\n";
    wcout << L"[ Модель 3б — CoolPinkProgram (50 експериментів) ]\n";
    for (int n : {10, 20, 30}) {
        wcout << L"  H^(" << n << L"):\n";
        double Hn = conditionalEntropyCoolPink(text, n, 50);
        wcout << L"    оцінка = " << Hn
              << L"  |  R(" << n << L") = " << 1.0 - Hn/H0 << L"\n";
    }
    wcout << L"\n";
    wcout << L"[ Частоти букв (відсортовано за спаданням) ]\n";
    auto sortedL = sortedFreqVec(letters);
    for (auto& p : sortedL)
        wcout << L"  '" << p.first << L"' : " << p.second << L"\n";
    string suffix = withSpaces ? "_space" : "_nospace";
    string matOvFile  = "bigrams_matrix_overlap"    + suffix + ".txt";
    string listOvFile = "bigrams_list_overlap"      + suffix + ".txt";
    saveBigramMatrix(b_ov, matOvFile,  withSpaces);
    saveBigramList  (b_ov, listOvFile);
    wcout << L"\n  [Матриця біграм (overlap) → "
          << wstring(matOvFile.begin(),  matOvFile.end())  << L"]\n";
    wcout << L"  [Список біграм  (overlap) → "
          << wstring(listOvFile.begin(), listOvFile.end()) << L"]\n";
    string matNoFile  = "bigrams_matrix_nooverlap"  + suffix + ".txt";
    string listNoFile = "bigrams_list_nooverlap"    + suffix + ".txt";
    saveBigramMatrix(b_no, matNoFile,  withSpaces);
    saveBigramList  (b_no, listNoFile);
    wcout << L"  [Матриця біграм (no overlap) → "
          << wstring(matNoFile.begin(),  matNoFile.end())  << L"]\n";
    wcout << L"  [Список біграм  (no overlap) → "
          << wstring(listNoFile.begin(), listNoFile.end()) << L"]\n";
}
int main() {
    locale::global(locale(""));
    wcout.imbue(locale());
    string filename;
    cout << "Введіть ім'я файлу: ";
    getline(cin, filename);
    checkFileExists(filename);
    wstring raw  = readFile(filename);
    wstring text = preprocess(raw);
    checkTextLength(text);
    analyze(text, true);
    analyze(removeSpaces(text), false);
    return 0;
}