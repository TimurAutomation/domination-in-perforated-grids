module

public import FrameADDO3

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr1797 : Tree := .node 185 tr2 tr0
def tr1798 : Tree := .node 182 tr2 tr1797
def tr1799 : Tree := .node 186 tr2 tr0
def tr1800 : Tree := .node 185 tr1799 tr0
def tr1801 : Tree := .node 181 tr1798 tr1800
def tr1802 : Tree := .node 181 tr1797 tr1800
def tr1803 : Tree := .node 180 tr1801 tr1802
def tr1804 : Tree := .node 181 tr1798 tr0
def tr1805 : Tree := .node 181 tr1797 tr0
def tr1806 : Tree := .node 180 tr1804 tr1805
def tr1807 : Tree := .node 138 tr1803 tr1806
def g40 : Cert (base vs cs) := Cert.group 40 [input 40,input 289,input 290,input 291] tr1807 (by decide +kernel)
def tr1818 : Tree := .node 189 tr2 tr0
def tr1819 : Tree := .node 188 tr1818 tr0
def tr1820 : Tree := .node 184 tr2 tr1819
def tr1821 : Tree := .node 188 tr2 tr0
def tr1822 : Tree := .node 184 tr1821 tr1819
def tr1823 : Tree := .node 183 tr1820 tr1822
def tr1824 : Tree := .node 182 tr1823 tr1822
def tr1825 : Tree := .node 184 tr2 tr0
def tr1826 : Tree := .node 184 tr1821 tr0
def tr1827 : Tree := .node 183 tr1825 tr1826
def tr1828 : Tree := .node 182 tr1827 tr1826
def tr1829 : Tree := .node 138 tr1824 tr1828
def g41 : Cert (base vs cs) := Cert.group 41 [input 41,input 329,input 330,input 331] tr1829 (by decide +kernel)
def tr1840 : Tree := .node 190 tr2 tr0
def tr1841 : Tree := .node 187 tr2 tr1840
def tr1842 : Tree := .node 191 tr2 tr0
def tr1843 : Tree := .node 190 tr1842 tr0
def tr1844 : Tree := .node 186 tr1841 tr1843
def tr1845 : Tree := .node 186 tr1840 tr1843
def tr1846 : Tree := .node 185 tr1844 tr1845
def tr1847 : Tree := .node 186 tr1841 tr0
def tr1848 : Tree := .node 186 tr1840 tr0
def tr1849 : Tree := .node 185 tr1847 tr1848
def tr1850 : Tree := .node 139 tr1846 tr1849
def g42 : Cert (base vs cs) := Cert.group 42 [input 42,input 292,input 293,input 294] tr1850 (by decide +kernel)
def tr1861 : Tree := .node 194 tr2 tr0
def tr1862 : Tree := .node 193 tr1861 tr0
def tr1863 : Tree := .node 189 tr2 tr1862
def tr1864 : Tree := .node 193 tr2 tr0
def tr1865 : Tree := .node 189 tr1864 tr1862
def tr1866 : Tree := .node 188 tr1863 tr1865
def tr1867 : Tree := .node 187 tr1866 tr1865
def tr1868 : Tree := .node 189 tr1864 tr0
def tr1869 : Tree := .node 188 tr1818 tr1868
def tr1870 : Tree := .node 187 tr1869 tr1868
def tr1871 : Tree := .node 139 tr1867 tr1870
def g43 : Cert (base vs cs) := Cert.group 43 [input 43,input 332,input 333,input 334] tr1871 (by decide +kernel)
def tr1882 : Tree := .node 195 tr2 tr0
def tr1883 : Tree := .node 192 tr2 tr1882
def tr1884 : Tree := .node 196 tr2 tr0
def tr1885 : Tree := .node 195 tr1884 tr0
def tr1886 : Tree := .node 191 tr1883 tr1885
def tr1887 : Tree := .node 191 tr1882 tr1885
def tr1888 : Tree := .node 190 tr1886 tr1887
def tr1889 : Tree := .node 191 tr1883 tr0
def tr1890 : Tree := .node 191 tr1882 tr0
def tr1891 : Tree := .node 190 tr1889 tr1890
def tr1892 : Tree := .node 140 tr1888 tr1891
def g44 : Cert (base vs cs) := Cert.group 44 [input 44,input 295,input 296,input 297] tr1892 (by decide +kernel)
def tr1903 : Tree := .node 199 tr2 tr0
def tr1904 : Tree := .node 198 tr1903 tr0
def tr1905 : Tree := .node 194 tr2 tr1904
def tr1906 : Tree := .node 198 tr2 tr0
def tr1907 : Tree := .node 194 tr1906 tr1904
def tr1908 : Tree := .node 193 tr1905 tr1907
def tr1909 : Tree := .node 192 tr1908 tr1907
def tr1910 : Tree := .node 194 tr1906 tr0
def tr1911 : Tree := .node 193 tr1861 tr1910
def tr1912 : Tree := .node 192 tr1911 tr1910
def tr1913 : Tree := .node 140 tr1909 tr1912
def g45 : Cert (base vs cs) := Cert.group 45 [input 45,input 335,input 336,input 337] tr1913 (by decide +kernel)
def tr1921 : Tree := .node 156 tr2 tr1884
def tr1922 : Tree := .node 155 tr1921 tr1884
def tr1923 : Tree := .node 197 tr2 tr0
def tr1924 : Tree := .node 196 tr1923 tr0
def tr1925 : Tree := .node 195 tr1924 tr0
def tr1926 : Tree := .node 154 tr1922 tr1925
def g46 : Cert (base vs cs) := Cert.group 46 [input 46,input 298,input 299,input 300] tr1926 (by decide +kernel)
def tr1934 : Tree := .node 205 tr2 tr0
def tr1935 : Tree := .node 199 tr2 tr1934
def tr1936 : Tree := .node 197 tr1904 tr0
def tr1937 : Tree := .node 157 tr1935 tr1936
def tr1938 : Tree := .node 157 tr1903 tr1936
def tr1939 : Tree := .node 156 tr1937 tr1938
def g47 : Cert (base vs cs) := Cert.group 47 [input 47,input 338,input 339,input 340] tr1939 (by decide +kernel)
def tr1950 : Tree := .node 210 tr2 tr0
def tr1951 : Tree := .node 203 tr2 tr1950
def tr1952 : Tree := .node 212 tr2 tr0
def tr1953 : Tree := .node 210 tr1952 tr0
def tr1954 : Tree := .node 202 tr1951 tr1953
def tr1955 : Tree := .node 202 tr1950 tr1953
def tr1956 : Tree := .node 200 tr1954 tr1955
def tr1957 : Tree := .node 202 tr1951 tr0
def tr1958 : Tree := .node 202 tr1950 tr0
def tr1959 : Tree := .node 200 tr1957 tr1958
def tr1960 : Tree := .node 141 tr1956 tr1959
def g48 : Cert (base vs cs) := Cert.group 48 [input 48,input 344,input 353,input 359] tr1960 (by decide +kernel)
def tr1971 : Tree := .node 214 tr2 tr0
def tr1972 : Tree := .node 211 tr1971 tr0
def tr1973 : Tree := .node 204 tr2 tr1972
def tr1974 : Tree := .node 211 tr2 tr0
def tr1975 : Tree := .node 204 tr1974 tr1972
def tr1976 : Tree := .node 203 tr1973 tr1975
def tr1977 : Tree := .node 201 tr1976 tr1975
def tr1978 : Tree := .node 204 tr2 tr0
def tr1979 : Tree := .node 204 tr1974 tr0
def tr1980 : Tree := .node 203 tr1978 tr1979
def tr1981 : Tree := .node 201 tr1980 tr1979
def tr1982 : Tree := .node 141 tr1977 tr1981
def g49 : Cert (base vs cs) := Cert.group 49 [input 49,input 346,input 354,input 361] tr1982 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
