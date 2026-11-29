import ErdosGyarfas.Rows.K15Data9
import ErdosGyarfas.Rows.K15Proof8

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1811 : RowForcing.Closed 15 s1811 :=
  checked [⟨s1810,f1810⟩] seg1811 valid1811

theorem f1812 : RowForcing.Closed 15 s1812 :=
  checked [⟨s1809,f1809⟩,⟨s1811,f1811⟩] seg1812 valid1812

theorem f1813 : RowForcing.Closed 15 s1813 :=
  checked [⟨s1805,f1805⟩,⟨s1809,f1809⟩,⟨s1812,f1812⟩] seg1813 valid1813

theorem f1814 : RowForcing.Closed 15 s1814 :=
  checked [⟨s1805,f1805⟩,⟨s1809,f1809⟩,⟨s1813,f1813⟩] seg1814 valid1814

theorem f1815 : RowForcing.Closed 15 s1815 :=
  checked [⟨s1805,f1805⟩,⟨s1814,f1814⟩] seg1815 valid1815

theorem f1816 : RowForcing.Closed 15 s1816 :=
  checked [⟨s1805,f1805⟩,⟨s1815,f1815⟩] seg1816 valid1816

theorem f1817 : RowForcing.Closed 15 s1817 :=
  checked [⟨s1816,f1816⟩] seg1817 valid1817

theorem f1818 : RowForcing.Closed 15 s1818 :=
  checked [] seg1818 valid1818

theorem f1819 : RowForcing.Closed 15 s1819 :=
  checked [⟨s1818,f1818⟩] seg1819 valid1819

theorem f1820 : RowForcing.Closed 15 s1820 :=
  checked [⟨s1819,f1819⟩] seg1820 valid1820

theorem f1821 : RowForcing.Closed 15 s1821 :=
  checked [⟨s1820,f1820⟩] seg1821 valid1821

theorem f1822 : RowForcing.Closed 15 s1822 :=
  checked [⟨s1821,f1821⟩] seg1822 valid1822

theorem f1823 : RowForcing.Closed 15 s1823 :=
  checked [⟨s1822,f1822⟩] seg1823 valid1823

theorem f1824 : RowForcing.Closed 15 s1824 :=
  checked [⟨s1823,f1823⟩] seg1824 valid1824

theorem f1825 : RowForcing.Closed 15 s1825 :=
  checked [⟨s1824,f1824⟩] seg1825 valid1825

theorem f1826 : RowForcing.Closed 15 s1826 :=
  checked [⟨s1825,f1825⟩] seg1826 valid1826

theorem f1827 : RowForcing.Closed 15 s1827 :=
  checked [] seg1827 valid1827

theorem f1828 : RowForcing.Closed 15 s1828 :=
  checked [⟨s1827,f1827⟩] seg1828 valid1828

theorem f1829 : RowForcing.Closed 15 s1829 :=
  checked [⟨s1828,f1828⟩] seg1829 valid1829

theorem f1830 : RowForcing.Closed 15 s1830 :=
  checked [⟨s1829,f1829⟩] seg1830 valid1830

theorem f1831 : RowForcing.Closed 15 s1831 :=
  checked [⟨s1830,f1830⟩] seg1831 valid1831

theorem f1832 : RowForcing.Closed 15 s1832 :=
  checked [⟨s1831,f1831⟩] seg1832 valid1832

theorem f1833 : RowForcing.Closed 15 s1833 :=
  checked [⟨s1832,f1832⟩] seg1833 valid1833

theorem f1834 : RowForcing.Closed 15 s1834 :=
  checked [⟨s1826,f1826⟩,⟨s1833,f1833⟩] seg1834 valid1834

theorem f1835 : RowForcing.Closed 15 s1835 :=
  checked [⟨s1817,f1817⟩,⟨s1834,f1834⟩] seg1835 valid1835

theorem f1836 : RowForcing.Closed 15 s1836 :=
  checked [⟨s1835,f1835⟩] seg1836 valid1836

theorem f1837 : RowForcing.Closed 15 s1837 :=
  checked [] seg1837 valid1837

theorem f1838 : RowForcing.Closed 15 s1838 :=
  checked [] seg1838 valid1838

theorem f1839 : RowForcing.Closed 15 s1839 :=
  checked [⟨s1838,f1838⟩] seg1839 valid1839

theorem f1840 : RowForcing.Closed 15 s1840 :=
  checked [⟨s1839,f1839⟩] seg1840 valid1840

theorem f1841 : RowForcing.Closed 15 s1841 :=
  checked [] seg1841 valid1841

theorem f1842 : RowForcing.Closed 15 s1842 :=
  checked [⟨s1841,f1841⟩] seg1842 valid1842

theorem f1843 : RowForcing.Closed 15 s1843 :=
  checked [⟨s1840,f1840⟩,⟨s1842,f1842⟩] seg1843 valid1843

theorem f1844 : RowForcing.Closed 15 s1844 :=
  checked [⟨s1837,f1837⟩,⟨s1843,f1843⟩] seg1844 valid1844

theorem f1845 : RowForcing.Closed 15 s1845 :=
  checked [⟨s1844,f1844⟩] seg1845 valid1845

theorem f1846 : RowForcing.Closed 15 s1846 :=
  checked [⟨s1845,f1845⟩] seg1846 valid1846

theorem f1847 : RowForcing.Closed 15 s1847 :=
  checked [⟨s1846,f1846⟩] seg1847 valid1847

theorem f1848 : RowForcing.Closed 15 s1848 :=
  checked [] seg1848 valid1848

theorem f1849 : RowForcing.Closed 15 s1849 :=
  checked [⟨s1847,f1847⟩,⟨s1848,f1848⟩] seg1849 valid1849

theorem f1850 : RowForcing.Closed 15 s1850 :=
  checked [⟨s1836,f1836⟩,⟨s1640,f1640⟩,⟨s1849,f1849⟩] seg1850 valid1850

theorem f1851 : RowForcing.Closed 15 s1851 :=
  checked [⟨s1836,f1836⟩,⟨s1640,f1640⟩,⟨s1850,f1850⟩] seg1851 valid1851

theorem f1852 : RowForcing.Closed 15 s1852 :=
  checked [] seg1852 valid1852

theorem f1853 : RowForcing.Closed 15 s1853 :=
  checked [] seg1853 valid1853

theorem f1854 : RowForcing.Closed 15 s1854 :=
  checked [⟨s1853,f1853⟩] seg1854 valid1854

theorem f1855 : RowForcing.Closed 15 s1855 :=
  checked [⟨s1854,f1854⟩] seg1855 valid1855

theorem f1856 : RowForcing.Closed 15 s1856 :=
  checked [] seg1856 valid1856

theorem f1857 : RowForcing.Closed 15 s1857 :=
  checked [⟨s1856,f1856⟩] seg1857 valid1857

theorem f1858 : RowForcing.Closed 15 s1858 :=
  checked [⟨s1855,f1855⟩,⟨s1857,f1857⟩] seg1858 valid1858

theorem f1859 : RowForcing.Closed 15 s1859 :=
  checked [⟨s1852,f1852⟩,⟨s1858,f1858⟩] seg1859 valid1859

theorem f1860 : RowForcing.Closed 15 s1860 :=
  checked [⟨s1859,f1859⟩] seg1860 valid1860

theorem f1861 : RowForcing.Closed 15 s1861 :=
  checked [⟨s1860,f1860⟩] seg1861 valid1861

theorem f1862 : RowForcing.Closed 15 s1862 :=
  checked [⟨s1861,f1861⟩] seg1862 valid1862

theorem f1863 : RowForcing.Closed 15 s1863 :=
  checked [] seg1863 valid1863

theorem f1864 : RowForcing.Closed 15 s1864 :=
  checked [⟨s1862,f1862⟩,⟨s1863,f1863⟩] seg1864 valid1864

theorem f1865 : RowForcing.Closed 15 s1865 :=
  checked [⟨s1629,f1629⟩,⟨s1851,f1851⟩,⟨s1864,f1864⟩] seg1865 valid1865

theorem f1866 : RowForcing.Closed 15 s1866 :=
  checked [⟨s1865,f1865⟩] seg1866 valid1866

theorem f1867 : RowForcing.Closed 15 s1867 :=
  checked [⟨s1866,f1866⟩] seg1867 valid1867

theorem f1868 : RowForcing.Closed 15 s1868 :=
  checked [] seg1868 valid1868

theorem f1869 : RowForcing.Closed 15 s1869 :=
  checked [⟨s1868,f1868⟩] seg1869 valid1869

theorem f1870 : RowForcing.Closed 15 s1870 :=
  checked [⟨s1869,f1869⟩] seg1870 valid1870

theorem f1871 : RowForcing.Closed 15 s1871 :=
  checked [⟨s1870,f1870⟩] seg1871 valid1871

theorem f1872 : RowForcing.Closed 15 s1872 :=
  checked [⟨s1871,f1871⟩] seg1872 valid1872

theorem f1873 : RowForcing.Closed 15 s1873 :=
  checked [⟨s1872,f1872⟩] seg1873 valid1873

theorem f1874 : RowForcing.Closed 15 s1874 :=
  checked [⟨s1873,f1873⟩] seg1874 valid1874

theorem f1875 : RowForcing.Closed 15 s1875 :=
  checked [⟨s1867,f1867⟩,⟨s1874,f1874⟩] seg1875 valid1875

theorem f1876 : RowForcing.Closed 15 s1876 :=
  checked [] seg1876 valid1876

theorem f1877 : RowForcing.Closed 15 s1877 :=
  checked [] seg1877 valid1877

theorem f1878 : RowForcing.Closed 15 s1878 :=
  checked [⟨s1877,f1877⟩] seg1878 valid1878

theorem f1879 : RowForcing.Closed 15 s1879 :=
  checked [⟨s1867,f1867⟩,⟨s1878,f1878⟩] seg1879 valid1879

theorem f1880 : RowForcing.Closed 15 s1880 :=
  checked [⟨s1794,f1794⟩,⟨s1879,f1879⟩] seg1880 valid1880

theorem f1881 : RowForcing.Closed 15 s1881 :=
  checked [⟨s1880,f1880⟩] seg1881 valid1881

theorem f1882 : RowForcing.Closed 15 s1882 :=
  checked [⟨s1794,f1794⟩,⟨s1881,f1881⟩] seg1882 valid1882

theorem f1883 : RowForcing.Closed 15 s1883 :=
  checked [⟨s1876,f1876⟩,⟨s1882,f1882⟩] seg1883 valid1883

theorem f1884 : RowForcing.Closed 15 s1884 :=
  checked [⟨s1867,f1867⟩,⟨s1883,f1883⟩] seg1884 valid1884

theorem f1885 : RowForcing.Closed 15 s1885 :=
  checked [⟨s1867,f1867⟩,⟨s1884,f1884⟩] seg1885 valid1885

theorem f1886 : RowForcing.Closed 15 s1886 :=
  checked [⟨s1794,f1794⟩,⟨s1867,f1867⟩,⟨s1885,f1885⟩] seg1886 valid1886

theorem f1887 : RowForcing.Closed 15 s1887 :=
  checked [⟨s1794,f1794⟩,⟨s1886,f1886⟩] seg1887 valid1887

theorem f1888 : RowForcing.Closed 15 s1888 :=
  checked [⟨s1887,f1887⟩] seg1888 valid1888

theorem f1889 : RowForcing.Closed 15 s1889 :=
  checked [⟨s1888,f1888⟩] seg1889 valid1889

theorem f1890 : RowForcing.Closed 15 s1890 :=
  checked [] seg1890 valid1890

theorem f1891 : RowForcing.Closed 15 s1891 :=
  checked [⟨s1890,f1890⟩] seg1891 valid1891

theorem f1892 : RowForcing.Closed 15 s1892 :=
  checked [⟨s1891,f1891⟩] seg1892 valid1892

theorem f1893 : RowForcing.Closed 15 s1893 :=
  checked [⟨s1892,f1892⟩] seg1893 valid1893

theorem f1894 : RowForcing.Closed 15 s1894 :=
  checked [] seg1894 valid1894

theorem f1895 : RowForcing.Closed 15 s1895 :=
  checked [] seg1895 valid1895

theorem f1896 : RowForcing.Closed 15 s1896 :=
  checked [⟨s1895,f1895⟩] seg1896 valid1896

theorem f1897 : RowForcing.Closed 15 s1897 :=
  checked [⟨s1867,f1867⟩,⟨s1896,f1896⟩] seg1897 valid1897

theorem f1898 : RowForcing.Closed 15 s1898 :=
  checked [⟨s1794,f1794⟩,⟨s1897,f1897⟩] seg1898 valid1898

theorem f1899 : RowForcing.Closed 15 s1899 :=
  checked [⟨s1898,f1898⟩] seg1899 valid1899

theorem f1900 : RowForcing.Closed 15 s1900 :=
  checked [⟨s1794,f1794⟩,⟨s1899,f1899⟩] seg1900 valid1900

theorem f1901 : RowForcing.Closed 15 s1901 :=
  checked [⟨s1894,f1894⟩,⟨s1900,f1900⟩] seg1901 valid1901

theorem f1902 : RowForcing.Closed 15 s1902 :=
  checked [⟨s1893,f1893⟩,⟨s1901,f1901⟩] seg1902 valid1902

theorem f1903 : RowForcing.Closed 15 s1903 :=
  checked [⟨s1893,f1893⟩,⟨s1902,f1902⟩] seg1903 valid1903

theorem f1904 : RowForcing.Closed 15 s1904 :=
  checked [⟨s1893,f1893⟩,⟨s1903,f1903⟩] seg1904 valid1904

theorem f1905 : RowForcing.Closed 15 s1905 :=
  checked [⟨s1893,f1893⟩,⟨s1904,f1904⟩] seg1905 valid1905

theorem f1906 : RowForcing.Closed 15 s1906 :=
  checked [⟨s1889,f1889⟩,⟨s1893,f1893⟩,⟨s1905,f1905⟩] seg1906 valid1906

theorem f1907 : RowForcing.Closed 15 s1907 :=
  checked [⟨s1889,f1889⟩,⟨s1893,f1893⟩,⟨s1906,f1906⟩] seg1907 valid1907

theorem f1908 : RowForcing.Closed 15 s1908 :=
  checked [⟨s1889,f1889⟩,⟨s1907,f1907⟩] seg1908 valid1908

theorem f1909 : RowForcing.Closed 15 s1909 :=
  checked [⟨s1889,f1889⟩,⟨s1908,f1908⟩] seg1909 valid1909

theorem f1910 : RowForcing.Closed 15 s1910 :=
  checked [⟨s1909,f1909⟩] seg1910 valid1910

theorem f1911 : RowForcing.Closed 15 s1911 :=
  checked [] seg1911 valid1911

theorem f1912 : RowForcing.Closed 15 s1912 :=
  checked [⟨s1911,f1911⟩] seg1912 valid1912

theorem f1913 : RowForcing.Closed 15 s1913 :=
  checked [⟨s1912,f1912⟩] seg1913 valid1913

theorem f1914 : RowForcing.Closed 15 s1914 :=
  checked [⟨s1913,f1913⟩] seg1914 valid1914

theorem f1915 : RowForcing.Closed 15 s1915 :=
  checked [⟨s1914,f1914⟩] seg1915 valid1915

theorem f1916 : RowForcing.Closed 15 s1916 :=
  checked [⟨s1915,f1915⟩] seg1916 valid1916

theorem f1917 : RowForcing.Closed 15 s1917 :=
  checked [⟨s1916,f1916⟩] seg1917 valid1917

theorem f1918 : RowForcing.Closed 15 s1918 :=
  checked [⟨s1917,f1917⟩] seg1918 valid1918

theorem f1919 : RowForcing.Closed 15 s1919 :=
  checked [⟨s1918,f1918⟩] seg1919 valid1919

theorem f1920 : RowForcing.Closed 15 s1920 :=
  checked [] seg1920 valid1920

theorem f1921 : RowForcing.Closed 15 s1921 :=
  checked [⟨s1920,f1920⟩] seg1921 valid1921

theorem f1922 : RowForcing.Closed 15 s1922 :=
  checked [⟨s1921,f1921⟩] seg1922 valid1922

theorem f1923 : RowForcing.Closed 15 s1923 :=
  checked [⟨s1922,f1922⟩] seg1923 valid1923

theorem f1924 : RowForcing.Closed 15 s1924 :=
  checked [⟨s1923,f1923⟩] seg1924 valid1924

theorem f1925 : RowForcing.Closed 15 s1925 :=
  checked [⟨s1924,f1924⟩] seg1925 valid1925

theorem f1926 : RowForcing.Closed 15 s1926 :=
  checked [⟨s1925,f1925⟩] seg1926 valid1926

theorem f1927 : RowForcing.Closed 15 s1927 :=
  checked [⟨s1919,f1919⟩,⟨s1926,f1926⟩] seg1927 valid1927

theorem f1928 : RowForcing.Closed 15 s1928 :=
  checked [⟨s1910,f1910⟩,⟨s1927,f1927⟩] seg1928 valid1928

theorem f1929 : RowForcing.Closed 15 s1929 :=
  checked [⟨s1928,f1928⟩] seg1929 valid1929

theorem f1930 : RowForcing.Closed 15 s1930 :=
  checked [] seg1930 valid1930

theorem f1931 : RowForcing.Closed 15 s1931 :=
  checked [⟨s1794,f1794⟩,⟨s1875,f1875⟩,⟨s1930,f1930⟩] seg1931 valid1931

theorem f1932 : RowForcing.Closed 15 s1932 :=
  checked [⟨s1931,f1931⟩] seg1932 valid1932

theorem f1933 : RowForcing.Closed 15 s1933 :=
  checked [⟨s1794,f1794⟩,⟨s1867,f1867⟩,⟨s1932,f1932⟩] seg1933 valid1933

theorem f1934 : RowForcing.Closed 15 s1934 :=
  checked [⟨s1933,f1933⟩] seg1934 valid1934

theorem f1935 : RowForcing.Closed 15 s1935 :=
  checked [] seg1935 valid1935

theorem f1936 : RowForcing.Closed 15 s1936 :=
  checked [⟨s1935,f1935⟩] seg1936 valid1936

theorem f1937 : RowForcing.Closed 15 s1937 :=
  checked [⟨s1936,f1936⟩] seg1937 valid1937

theorem f1938 : RowForcing.Closed 15 s1938 :=
  checked [⟨s1937,f1937⟩] seg1938 valid1938

theorem f1939 : RowForcing.Closed 15 s1939 :=
  checked [⟨s1938,f1938⟩] seg1939 valid1939

theorem f1940 : RowForcing.Closed 15 s1940 :=
  checked [⟨s1939,f1939⟩] seg1940 valid1940

theorem f1941 : RowForcing.Closed 15 s1941 :=
  checked [⟨s1940,f1940⟩] seg1941 valid1941

theorem f1942 : RowForcing.Closed 15 s1942 :=
  checked [⟨s1934,f1934⟩,⟨s1941,f1941⟩] seg1942 valid1942

theorem f1943 : RowForcing.Closed 15 s1943 :=
  checked [⟨s1934,f1934⟩,⟨s1942,f1942⟩] seg1943 valid1943

theorem f1944 : RowForcing.Closed 15 s1944 :=
  checked [⟨s1934,f1934⟩,⟨s1943,f1943⟩] seg1944 valid1944

theorem f1945 : RowForcing.Closed 15 s1945 :=
  checked [⟨s1934,f1934⟩,⟨s1944,f1944⟩] seg1945 valid1945

theorem f1946 : RowForcing.Closed 15 s1946 :=
  checked [] seg1946 valid1946

theorem f1947 : RowForcing.Closed 15 s1947 :=
  checked [⟨s1945,f1945⟩] seg1947 valid1947

theorem f1948 : RowForcing.Closed 15 s1948 :=
  checked [⟨s1947,f1947⟩] seg1948 valid1948

end ErdosGyarfas.Rows.K15
