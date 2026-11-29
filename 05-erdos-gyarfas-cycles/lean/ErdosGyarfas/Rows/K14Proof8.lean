import ErdosGyarfas.Rows.K14Data8
import ErdosGyarfas.Rows.K14Proof7

namespace ErdosGyarfas.Rows.K14
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1891 : RowForcing.Closed 14 s1891 :=
  checked [⟨s1890,f1890⟩] seg1891 valid1891

theorem f1892 : RowForcing.Closed 14 s1892 :=
  checked [⟨s1891,f1891⟩] seg1892 valid1892

theorem f1893 : RowForcing.Closed 14 s1893 :=
  checked [] seg1893 valid1893

theorem f1894 : RowForcing.Closed 14 s1894 :=
  checked [⟨s1893,f1893⟩] seg1894 valid1894

theorem f1895 : RowForcing.Closed 14 s1895 :=
  checked [⟨s1894,f1894⟩] seg1895 valid1895

theorem f1896 : RowForcing.Closed 14 s1896 :=
  checked [] seg1896 valid1896

theorem f1897 : RowForcing.Closed 14 s1897 :=
  checked [⟨s1896,f1896⟩] seg1897 valid1897

theorem f1898 : RowForcing.Closed 14 s1898 :=
  checked [⟨s1895,f1895⟩,⟨s1897,f1897⟩] seg1898 valid1898

theorem f1899 : RowForcing.Closed 14 s1899 :=
  checked [⟨s1895,f1895⟩,⟨s1898,f1898⟩] seg1899 valid1899

theorem f1900 : RowForcing.Closed 14 s1900 :=
  checked [⟨s1899,f1899⟩] seg1900 valid1900

theorem f1901 : RowForcing.Closed 14 s1901 :=
  checked [⟨s1900,f1900⟩] seg1901 valid1901

theorem f1902 : RowForcing.Closed 14 s1902 :=
  checked [⟨s1901,f1901⟩] seg1902 valid1902

theorem f1903 : RowForcing.Closed 14 s1903 :=
  checked [⟨s1902,f1902⟩] seg1903 valid1903

theorem f1904 : RowForcing.Closed 14 s1904 :=
  checked [⟨s1878,f1878⟩,⟨s1903,f1903⟩] seg1904 valid1904

theorem f1905 : RowForcing.Closed 14 s1905 :=
  checked [⟨s1892,f1892⟩,⟨s1903,f1903⟩,⟨s1904,f1904⟩] seg1905 valid1905

theorem f1906 : RowForcing.Closed 14 s1906 :=
  checked [⟨s1892,f1892⟩,⟨s1905,f1905⟩] seg1906 valid1906

theorem f1907 : RowForcing.Closed 14 s1907 :=
  checked [⟨s1892,f1892⟩,⟨s1906,f1906⟩] seg1907 valid1907

theorem f1908 : RowForcing.Closed 14 s1908 :=
  checked [⟨s1907,f1907⟩] seg1908 valid1908

theorem f1909 : RowForcing.Closed 14 s1909 :=
  checked [⟨s1908,f1908⟩] seg1909 valid1909

theorem f1910 : RowForcing.Closed 14 s1910 :=
  checked [⟨s460,f460⟩,⟨s944,f944⟩] seg1910 valid1910

theorem f1911 : RowForcing.Closed 14 s1911 :=
  checked [⟨s1049,f1049⟩,⟨s460,f460⟩] seg1911 valid1911

theorem f1912 : RowForcing.Closed 14 s1912 :=
  checked [] seg1912 valid1912

theorem f1913 : RowForcing.Closed 14 s1913 :=
  checked [⟨s1910,f1910⟩,⟨s460,f460⟩,⟨s1888,f1888⟩,⟨s1049,f1049⟩,⟨s1909,f1909⟩,⟨s1886,f1886⟩,⟨s1887,f1887⟩,⟨s1911,f1911⟩,⟨s1912,f1912⟩] seg1913 valid1913

theorem f1914 : RowForcing.Closed 14 s1914 :=
  checked [⟨s1913,f1913⟩] seg1914 valid1914

theorem f1915 : RowForcing.Closed 14 s1915 :=
  checked [⟨s1910,f1910⟩,⟨s460,f460⟩,⟨s1888,f1888⟩,⟨s1049,f1049⟩,⟨s1909,f1909⟩,⟨s1886,f1886⟩,⟨s1887,f1887⟩,⟨s1911,f1911⟩,⟨s1914,f1914⟩] seg1915 valid1915

theorem f1916 : RowForcing.Closed 14 s1916 :=
  checked [⟨s1915,f1915⟩] seg1916 valid1916

theorem f1917 : RowForcing.Closed 14 s1917 :=
  checked [⟨s1887,f1887⟩,⟨s1049,f1049⟩,⟨s1886,f1886⟩,⟨s944,f944⟩,⟨s1888,f1888⟩,⟨s460,f460⟩,⟨s1909,f1909⟩,⟨s1910,f1910⟩,⟨s1911,f1911⟩,⟨s1913,f1913⟩,⟨s1916,f1916⟩] seg1917 valid1917

theorem f1918 : RowForcing.Closed 14 s1918 :=
  checked [⟨s1887,f1887⟩,⟨s1049,f1049⟩,⟨s1886,f1886⟩,⟨s944,f944⟩,⟨s1888,f1888⟩,⟨s460,f460⟩,⟨s1909,f1909⟩,⟨s1910,f1910⟩,⟨s1911,f1911⟩,⟨s1917,f1917⟩] seg1918 valid1918

theorem f1919 : RowForcing.Closed 14 s1919 :=
  checked [⟨s1853,f1853⟩,⟨s460,f460⟩,⟨s1851,f1851⟩,⟨s1881,f1881⟩,⟨s1878,f1878⟩,⟨s1282,f1282⟩,⟨s1875,f1875⟩,⟨s1869,f1869⟩,⟨s1049,f1049⟩,⟨s1886,f1886⟩,⟨s1918,f1918⟩] seg1919 valid1919

theorem f1920 : RowForcing.Closed 14 s1920 :=
  checked [⟨s1851,f1851⟩,⟨s1049,f1049⟩,⟨s1853,f1853⟩,⟨s1869,f1869⟩,⟨s1875,f1875⟩,⟨s1282,f1282⟩,⟨s1878,f1878⟩,⟨s1881,f1881⟩,⟨s460,f460⟩,⟨s1919,f1919⟩] seg1920 valid1920

theorem f1921 : RowForcing.Closed 14 s1921 :=
  checked [⟨s901,f901⟩,⟨s1282,f1282⟩,⟨s1285,f1285⟩,⟨s1850,f1850⟩,⟨s1920,f1920⟩] seg1921 valid1921

theorem f1922 : RowForcing.Closed 14 s1922 :=
  checked [⟨s1837,f1837⟩] seg1922 valid1922

theorem f1923 : RowForcing.Closed 14 s1923 :=
  checked [⟨s1765,f1765⟩] seg1923 valid1923

theorem f1924 : RowForcing.Closed 14 s1924 :=
  checked [⟨s1812,f1812⟩] seg1924 valid1924

theorem f1925 : RowForcing.Closed 14 s1925 :=
  checked [] seg1925 valid1925

theorem f1926 : RowForcing.Closed 14 s1926 :=
  checked [⟨s35,f35⟩,⟨s969,f969⟩,⟨s433,f433⟩,⟨s1837,f1837⟩,⟨s1925,f1925⟩] seg1926 valid1926

theorem f1927 : RowForcing.Closed 14 s1927 :=
  checked [⟨s439,f439⟩,⟨s1194,f1194⟩,⟨s1198,f1198⟩,⟨s1926,f1926⟩] seg1927 valid1927

theorem f1928 : RowForcing.Closed 14 s1928 :=
  checked [⟨s1202,f1202⟩,⟨s1206,f1206⟩,⟨s1927,f1927⟩] seg1928 valid1928

theorem f1929 : RowForcing.Closed 14 s1929 :=
  checked [] seg1929 valid1929

theorem f1930 : RowForcing.Closed 14 s1930 :=
  checked [⟨s1929,f1929⟩] seg1930 valid1930

theorem f1931 : RowForcing.Closed 14 s1931 :=
  checked [⟨s1930,f1930⟩] seg1931 valid1931

theorem f1932 : RowForcing.Closed 14 s1932 :=
  checked [⟨s1931,f1931⟩] seg1932 valid1932

theorem f1933 : RowForcing.Closed 14 s1933 :=
  checked [⟨s439,f439⟩,⟨s1932,f1932⟩] seg1933 valid1933

theorem f1934 : RowForcing.Closed 14 s1934 :=
  checked [] seg1934 valid1934

theorem f1935 : RowForcing.Closed 14 s1935 :=
  checked [⟨s1934,f1934⟩] seg1935 valid1935

theorem f1936 : RowForcing.Closed 14 s1936 :=
  checked [] seg1936 valid1936

theorem f1937 : RowForcing.Closed 14 s1937 :=
  checked [⟨s1933,f1933⟩,⟨s1936,f1936⟩] seg1937 valid1937

theorem f1938 : RowForcing.Closed 14 s1938 :=
  checked [⟨s1933,f1933⟩,⟨s1937,f1937⟩] seg1938 valid1938

theorem f1939 : RowForcing.Closed 14 s1939 :=
  checked [⟨s439,f439⟩,⟨s1938,f1938⟩] seg1939 valid1939

theorem f1940 : RowForcing.Closed 14 s1940 :=
  checked [⟨s1935,f1935⟩,⟨s1939,f1939⟩] seg1940 valid1940

theorem f1941 : RowForcing.Closed 14 s1941 :=
  checked [⟨s1933,f1933⟩,⟨s1940,f1940⟩] seg1941 valid1941

theorem f1942 : RowForcing.Closed 14 s1942 :=
  checked [⟨s1935,f1935⟩,⟨s1941,f1941⟩] seg1942 valid1942

theorem f1943 : RowForcing.Closed 14 s1943 :=
  checked [⟨s439,f439⟩,⟨s1942,f1942⟩] seg1943 valid1943

theorem f1944 : RowForcing.Closed 14 s1944 :=
  checked [] seg1944 valid1944

theorem f1945 : RowForcing.Closed 14 s1945 :=
  checked [] seg1945 valid1945

theorem f1946 : RowForcing.Closed 14 s1946 :=
  checked [⟨s1933,f1933⟩,⟨s1945,f1945⟩] seg1946 valid1946

theorem f1947 : RowForcing.Closed 14 s1947 :=
  checked [⟨s1933,f1933⟩,⟨s1946,f1946⟩] seg1947 valid1947

theorem f1948 : RowForcing.Closed 14 s1948 :=
  checked [⟨s1933,f1933⟩,⟨s1944,f1944⟩,⟨s1947,f1947⟩] seg1948 valid1948

theorem f1949 : RowForcing.Closed 14 s1949 :=
  checked [⟨s1943,f1943⟩,⟨s1948,f1948⟩] seg1949 valid1949

theorem f1950 : RowForcing.Closed 14 s1950 :=
  checked [⟨s1933,f1933⟩,⟨s1949,f1949⟩] seg1950 valid1950

theorem f1951 : RowForcing.Closed 14 s1951 :=
  checked [⟨s1933,f1933⟩,⟨s1950,f1950⟩] seg1951 valid1951

theorem f1952 : RowForcing.Closed 14 s1952 :=
  checked [⟨s1928,f1928⟩,⟨s1951,f1951⟩] seg1952 valid1952

theorem f1953 : RowForcing.Closed 14 s1953 :=
  checked [] seg1953 valid1953

theorem f1954 : RowForcing.Closed 14 s1954 :=
  checked [⟨s1953,f1953⟩] seg1954 valid1954

theorem f1955 : RowForcing.Closed 14 s1955 :=
  checked [⟨s1954,f1954⟩] seg1955 valid1955

theorem f1956 : RowForcing.Closed 14 s1956 :=
  checked [] seg1956 valid1956

theorem f1957 : RowForcing.Closed 14 s1957 :=
  checked [⟨s1956,f1956⟩] seg1957 valid1957

theorem f1958 : RowForcing.Closed 14 s1958 :=
  checked [⟨s1955,f1955⟩,⟨s1957,f1957⟩] seg1958 valid1958

theorem f1959 : RowForcing.Closed 14 s1959 :=
  checked [⟨s1133,f1133⟩,⟨s1958,f1958⟩] seg1959 valid1959

theorem f1960 : RowForcing.Closed 14 s1960 :=
  checked [⟨s1959,f1959⟩] seg1960 valid1960

theorem f1961 : RowForcing.Closed 14 s1961 :=
  checked [⟨s1960,f1960⟩] seg1961 valid1961

theorem f1962 : RowForcing.Closed 14 s1962 :=
  checked [⟨s1366,f1366⟩,⟨s1961,f1961⟩] seg1962 valid1962

theorem f1963 : RowForcing.Closed 14 s1963 :=
  checked [⟨s1962,f1962⟩] seg1963 valid1963

theorem f1964 : RowForcing.Closed 14 s1964 :=
  checked [] seg1964 valid1964

theorem f1965 : RowForcing.Closed 14 s1965 :=
  checked [⟨s1964,f1964⟩] seg1965 valid1965

theorem f1966 : RowForcing.Closed 14 s1966 :=
  checked [⟨s1965,f1965⟩] seg1966 valid1966

theorem f1967 : RowForcing.Closed 14 s1967 :=
  checked [] seg1967 valid1967

theorem f1968 : RowForcing.Closed 14 s1968 :=
  checked [⟨s1967,f1967⟩] seg1968 valid1968

theorem f1969 : RowForcing.Closed 14 s1969 :=
  checked [⟨s1966,f1966⟩,⟨s1968,f1968⟩] seg1969 valid1969

theorem f1970 : RowForcing.Closed 14 s1970 :=
  checked [⟨s1963,f1963⟩,⟨s1969,f1969⟩] seg1970 valid1970

theorem f1971 : RowForcing.Closed 14 s1971 :=
  checked [⟨s1963,f1963⟩,⟨s1970,f1970⟩] seg1971 valid1971

theorem f1972 : RowForcing.Closed 14 s1972 :=
  checked [⟨s1971,f1971⟩] seg1972 valid1972

theorem f1973 : RowForcing.Closed 14 s1973 :=
  checked [] seg1973 valid1973

theorem f1974 : RowForcing.Closed 14 s1974 :=
  checked [⟨s1973,f1973⟩] seg1974 valid1974

theorem f1975 : RowForcing.Closed 14 s1975 :=
  checked [⟨s1974,f1974⟩] seg1975 valid1975

theorem f1976 : RowForcing.Closed 14 s1976 :=
  checked [⟨s1975,f1975⟩] seg1976 valid1976

theorem f1977 : RowForcing.Closed 14 s1977 :=
  checked [] seg1977 valid1977

theorem f1978 : RowForcing.Closed 14 s1978 :=
  checked [⟨s1977,f1977⟩] seg1978 valid1978

theorem f1979 : RowForcing.Closed 14 s1979 :=
  checked [⟨s1978,f1978⟩] seg1979 valid1979

theorem f1980 : RowForcing.Closed 14 s1980 :=
  checked [⟨s1979,f1979⟩] seg1980 valid1980

theorem f1981 : RowForcing.Closed 14 s1981 :=
  checked [⟨s1980,f1980⟩] seg1981 valid1981

theorem f1982 : RowForcing.Closed 14 s1982 :=
  checked [] seg1982 valid1982

theorem f1983 : RowForcing.Closed 14 s1983 :=
  checked [⟨s1982,f1982⟩] seg1983 valid1983

theorem f1984 : RowForcing.Closed 14 s1984 :=
  checked [⟨s1983,f1983⟩] seg1984 valid1984

theorem f1985 : RowForcing.Closed 14 s1985 :=
  checked [⟨s300,f300⟩] seg1985 valid1985

theorem f1986 : RowForcing.Closed 14 s1986 :=
  checked [⟨s1985,f1985⟩,⟨s300,f300⟩] seg1986 valid1986

theorem f1987 : RowForcing.Closed 14 s1987 :=
  checked [⟨s1986,f1986⟩] seg1987 valid1987

theorem f1988 : RowForcing.Closed 14 s1988 :=
  checked [] seg1988 valid1988

theorem f1989 : RowForcing.Closed 14 s1989 :=
  checked [] seg1989 valid1989

theorem f1990 : RowForcing.Closed 14 s1990 :=
  checked [⟨s1989,f1989⟩,⟨s1921,f1921⟩] seg1990 valid1990

theorem f1991 : RowForcing.Closed 14 s1991 :=
  checked [⟨s1990,f1990⟩] seg1991 valid1991

theorem f1992 : RowForcing.Closed 14 s1992 :=
  checked [⟨s1988,f1988⟩,⟨s1991,f1991⟩] seg1992 valid1992

theorem f1993 : RowForcing.Closed 14 s1993 :=
  checked [⟨s1992,f1992⟩] seg1993 valid1993

theorem f1994 : RowForcing.Closed 14 s1994 :=
  checked [⟨s1993,f1993⟩] seg1994 valid1994

theorem f1995 : RowForcing.Closed 14 s1995 :=
  checked [] seg1995 valid1995

theorem f1996 : RowForcing.Closed 14 s1996 :=
  checked [⟨s1995,f1995⟩] seg1996 valid1996

theorem f1997 : RowForcing.Closed 14 s1997 :=
  checked [⟨s1996,f1996⟩] seg1997 valid1997

theorem f1998 : RowForcing.Closed 14 s1998 :=
  checked [⟨s1988,f1988⟩,⟨s1997,f1997⟩] seg1998 valid1998

theorem f1999 : RowForcing.Closed 14 s1999 :=
  checked [⟨s1988,f1988⟩,⟨s1994,f1994⟩,⟨s1270,f1270⟩,⟨s1998,f1998⟩] seg1999 valid1999

theorem f2000 : RowForcing.Closed 14 s2000 :=
  checked [⟨s1984,f1984⟩,⟨s1987,f1987⟩,⟨s1270,f1270⟩,⟨s1999,f1999⟩] seg2000 valid2000

theorem f2001 : RowForcing.Closed 14 s2001 :=
  checked [⟨s1984,f1984⟩,⟨s1987,f1987⟩,⟨s1270,f1270⟩,⟨s2000,f2000⟩] seg2001 valid2001

theorem f2002 : RowForcing.Closed 14 s2002 :=
  checked [⟨s1972,f1972⟩,⟨s1976,f1976⟩,⟨s1981,f1981⟩,⟨s1984,f1984⟩,⟨s2001,f2001⟩,⟨s520,f520⟩,⟨s944,f944⟩] seg2002 valid2002

theorem f2003 : RowForcing.Closed 14 s2003 :=
  checked [⟨s1145,f1145⟩,⟨s1158,f1158⟩,⟨s1172,f1172⟩,⟨s1183,f1183⟩,⟨s2002,f2002⟩] seg2003 valid2003

theorem f2004 : RowForcing.Closed 14 s2004 :=
  checked [] seg2004 valid2004

theorem f2005 : RowForcing.Closed 14 s2005 :=
  checked [⟨s2004,f2004⟩] seg2005 valid2005

theorem f2006 : RowForcing.Closed 14 s2006 :=
  checked [⟨s506,f506⟩,⟨s2005,f2005⟩] seg2006 valid2006

theorem f2007 : RowForcing.Closed 14 s2007 :=
  checked [] seg2007 valid2007

theorem f2008 : RowForcing.Closed 14 s2008 :=
  checked [⟨s506,f506⟩,⟨s2007,f2007⟩] seg2008 valid2008

theorem f2009 : RowForcing.Closed 14 s2009 :=
  checked [⟨s506,f506⟩,⟨s2006,f2006⟩,⟨s2008,f2008⟩] seg2009 valid2009

theorem f2010 : RowForcing.Closed 14 s2010 :=
  checked [⟨s2009,f2009⟩] seg2010 valid2010

theorem f2011 : RowForcing.Closed 14 s2011 :=
  checked [⟨s2010,f2010⟩] seg2011 valid2011

theorem f2012 : RowForcing.Closed 14 s2012 :=
  checked [] seg2012 valid2012

theorem f2013 : RowForcing.Closed 14 s2013 :=
  checked [⟨s726,f726⟩,⟨s2012,f2012⟩] seg2013 valid2013

theorem f2014 : RowForcing.Closed 14 s2014 :=
  checked [⟨s2013,f2013⟩] seg2014 valid2014

theorem f2015 : RowForcing.Closed 14 s2015 :=
  checked [⟨s2011,f2011⟩,⟨s2014,f2014⟩] seg2015 valid2015

theorem f2016 : RowForcing.Closed 14 s2016 :=
  checked [⟨s143,f143⟩,⟨s383,f383⟩,⟨s390,f390⟩,⟨s26,f26⟩,⟨s27,f27⟩,⟨s1269,f1269⟩,⟨s391,f391⟩,⟨s1263,f1263⟩,⟨s2015,f2015⟩] seg2016 valid2016

theorem f2017 : RowForcing.Closed 14 s2017 :=
  checked [] seg2017 valid2017

theorem f2018 : RowForcing.Closed 14 s2018 :=
  checked [⟨s2017,f2017⟩] seg2018 valid2018

theorem f2019 : RowForcing.Closed 14 s2019 :=
  checked [⟨s2018,f2018⟩] seg2019 valid2019

theorem f2020 : RowForcing.Closed 14 s2020 :=
  checked [⟨s2019,f2019⟩] seg2020 valid2020

theorem f2021 : RowForcing.Closed 14 s2021 :=
  checked [] seg2021 valid2021

theorem f2022 : RowForcing.Closed 14 s2022 :=
  checked [⟨s2021,f2021⟩] seg2022 valid2022

theorem f2023 : RowForcing.Closed 14 s2023 :=
  checked [⟨s2020,f2020⟩,⟨s1118,f1118⟩,⟨s2022,f2022⟩] seg2023 valid2023

theorem f2024 : RowForcing.Closed 14 s2024 :=
  checked [⟨s1117,f1117⟩,⟨s1118,f1118⟩,⟨s2023,f2023⟩] seg2024 valid2024

theorem f2025 : RowForcing.Closed 14 s2025 :=
  checked [⟨s1117,f1117⟩,⟨s2024,f2024⟩] seg2025 valid2025

theorem f2026 : RowForcing.Closed 14 s2026 :=
  checked [⟨s1362,f1362⟩] seg2026 valid2026

theorem f2027 : RowForcing.Closed 14 s2027 :=
  checked [⟨s2026,f2026⟩] seg2027 valid2027

theorem f2028 : RowForcing.Closed 14 s2028 :=
  checked [⟨s2027,f2027⟩] seg2028 valid2028

theorem f2029 : RowForcing.Closed 14 s2029 :=
  checked [⟨s2027,f2027⟩,⟨s2028,f2028⟩] seg2029 valid2029

theorem f2030 : RowForcing.Closed 14 s2030 :=
  checked [⟨s2029,f2029⟩] seg2030 valid2030

theorem f2031 : RowForcing.Closed 14 s2031 :=
  checked [⟨s2030,f2030⟩] seg2031 valid2031

theorem f2032 : RowForcing.Closed 14 s2032 :=
  checked [] seg2032 valid2032

theorem f2033 : RowForcing.Closed 14 s2033 :=
  checked [⟨s2032,f2032⟩] seg2033 valid2033

theorem f2034 : RowForcing.Closed 14 s2034 :=
  checked [⟨s545,f545⟩,⟨s2033,f2033⟩] seg2034 valid2034

theorem f2035 : RowForcing.Closed 14 s2035 :=
  checked [⟨s21,f21⟩,⟨s2025,f2025⟩,⟨s340,f340⟩,⟨s2029,f2029⟩,⟨s2031,f2031⟩,⟨s2034,f2034⟩] seg2035 valid2035

theorem f2036 : RowForcing.Closed 14 s2036 :=
  checked [] seg2036 valid2036

theorem f2037 : RowForcing.Closed 14 s2037 :=
  checked [⟨s2036,f2036⟩] seg2037 valid2037

theorem f2038 : RowForcing.Closed 14 s2038 :=
  checked [⟨s2037,f2037⟩] seg2038 valid2038

theorem f2039 : RowForcing.Closed 14 s2039 :=
  checked [] seg2039 valid2039

theorem f2040 : RowForcing.Closed 14 s2040 :=
  checked [⟨s2039,f2039⟩] seg2040 valid2040

theorem f2041 : RowForcing.Closed 14 s2041 :=
  checked [⟨s2038,f2038⟩,⟨s2040,f2040⟩] seg2041 valid2041

theorem f2042 : RowForcing.Closed 14 s2042 :=
  checked [⟨s1113,f1113⟩,⟨s2041,f2041⟩] seg2042 valid2042

theorem f2043 : RowForcing.Closed 14 s2043 :=
  checked [⟨s2042,f2042⟩] seg2043 valid2043

theorem f2044 : RowForcing.Closed 14 s2044 :=
  checked [⟨s2043,f2043⟩,⟨s332,f332⟩,⟨s986,f986⟩] seg2044 valid2044

theorem f2045 : RowForcing.Closed 14 s2045 :=
  checked [⟨s314,f314⟩,⟨s1109,f1109⟩,⟨s1113,f1113⟩,⟨s20,f20⟩,⟨s1101,f1101⟩,⟨s2044,f2044⟩] seg2045 valid2045

theorem f2046 : RowForcing.Closed 14 s2046 :=
  checked [] seg2046 valid2046

theorem f2047 : RowForcing.Closed 14 s2047 :=
  checked [⟨s2046,f2046⟩] seg2047 valid2047

theorem f2048 : RowForcing.Closed 14 s2048 :=
  checked [⟨s2047,f2047⟩] seg2048 valid2048

theorem f2049 : RowForcing.Closed 14 s2049 :=
  checked [] seg2049 valid2049

theorem f2050 : RowForcing.Closed 14 s2050 :=
  checked [⟨s2049,f2049⟩] seg2050 valid2050

theorem f2051 : RowForcing.Closed 14 s2051 :=
  checked [⟨s2048,f2048⟩,⟨s2050,f2050⟩] seg2051 valid2051

theorem f2052 : RowForcing.Closed 14 s2052 :=
  checked [⟨s2051,f2051⟩] seg2052 valid2052

theorem f2053 : RowForcing.Closed 14 s2053 :=
  checked [⟨s2052,f2052⟩] seg2053 valid2053

theorem f2054 : RowForcing.Closed 14 s2054 :=
  checked [⟨s2053,f2053⟩,⟨s986,f986⟩] seg2054 valid2054

theorem f2055 : RowForcing.Closed 14 s2055 :=
  checked [⟨s1109,f1109⟩,⟨s1107,f1107⟩,⟨s20,f20⟩,⟨s2054,f2054⟩] seg2055 valid2055

theorem f2056 : RowForcing.Closed 14 s2056 :=
  checked [⟨s2055,f2055⟩] seg2056 valid2056

theorem f2057 : RowForcing.Closed 14 s2057 :=
  checked [⟨s986,f986⟩] seg2057 valid2057

theorem f2058 : RowForcing.Closed 14 s2058 :=
  checked [] seg2058 valid2058

theorem f2059 : RowForcing.Closed 14 s2059 :=
  checked [⟨s1952,f1952⟩,⟨s1102,f1102⟩,⟨s1812,f1812⟩,⟨s2058,f2058⟩] seg2059 valid2059

theorem f2060 : RowForcing.Closed 14 s2060 :=
  checked [⟨s1113,f1113⟩,⟨s2059,f2059⟩] seg2060 valid2060

theorem f2061 : RowForcing.Closed 14 s2061 :=
  checked [⟨s2060,f2060⟩] seg2061 valid2061

theorem f2062 : RowForcing.Closed 14 s2062 :=
  checked [⟨s2061,f2061⟩,⟨s332,f332⟩,⟨s986,f986⟩] seg2062 valid2062

theorem f2063 : RowForcing.Closed 14 s2063 :=
  checked [⟨s314,f314⟩,⟨s1109,f1109⟩,⟨s1113,f1113⟩,⟨s20,f20⟩,⟨s2057,f2057⟩,⟨s2062,f2062⟩] seg2063 valid2063

theorem f2064 : RowForcing.Closed 14 s2064 :=
  checked [⟨s332,f332⟩,⟨s986,f986⟩,⟨s1106,f1106⟩,⟨s2056,f2056⟩,⟨s2063,f2063⟩] seg2064 valid2064

theorem f2065 : RowForcing.Closed 14 s2065 :=
  checked [⟨s2045,f2045⟩,⟨s2064,f2064⟩] seg2065 valid2065

theorem f2066 : RowForcing.Closed 14 s2066 :=
  checked [] seg2066 valid2066

theorem f2067 : RowForcing.Closed 14 s2067 :=
  checked [⟨s2066,f2066⟩] seg2067 valid2067

theorem f2068 : RowForcing.Closed 14 s2068 :=
  checked [⟨s2067,f2067⟩] seg2068 valid2068

theorem f2069 : RowForcing.Closed 14 s2069 :=
  checked [⟨s2068,f2068⟩] seg2069 valid2069

theorem f2070 : RowForcing.Closed 14 s2070 :=
  checked [] seg2070 valid2070

theorem f2071 : RowForcing.Closed 14 s2071 :=
  checked [⟨s2070,f2070⟩] seg2071 valid2071

theorem f2072 : RowForcing.Closed 14 s2072 :=
  checked [⟨s2069,f2069⟩,⟨s2071,f2071⟩] seg2072 valid2072

theorem f2073 : RowForcing.Closed 14 s2073 :=
  checked [⟨s2072,f2072⟩] seg2073 valid2073

theorem f2074 : RowForcing.Closed 14 s2074 :=
  checked [⟨s2073,f2073⟩] seg2074 valid2074

theorem f2075 : RowForcing.Closed 14 s2075 :=
  checked [] seg2075 valid2075

theorem f2076 : RowForcing.Closed 14 s2076 :=
  checked [⟨s2075,f2075⟩] seg2076 valid2076

theorem f2077 : RowForcing.Closed 14 s2077 :=
  checked [⟨s2076,f2076⟩] seg2077 valid2077

theorem f2078 : RowForcing.Closed 14 s2078 :=
  checked [⟨s2077,f2077⟩] seg2078 valid2078

theorem f2079 : RowForcing.Closed 14 s2079 :=
  checked [] seg2079 valid2079

theorem f2080 : RowForcing.Closed 14 s2080 :=
  checked [⟨s2079,f2079⟩] seg2080 valid2080

theorem f2081 : RowForcing.Closed 14 s2081 :=
  checked [⟨s2078,f2078⟩,⟨s2080,f2080⟩] seg2081 valid2081

theorem f2082 : RowForcing.Closed 14 s2082 :=
  checked [⟨s2078,f2078⟩,⟨s2081,f2081⟩] seg2082 valid2082

theorem f2083 : RowForcing.Closed 14 s2083 :=
  checked [⟨s2074,f2074⟩,⟨s2065,f2065⟩,⟨s2082,f2082⟩] seg2083 valid2083

theorem f2084 : RowForcing.Closed 14 s2084 :=
  checked [⟨s2074,f2074⟩,⟨s2065,f2065⟩,⟨s2083,f2083⟩] seg2084 valid2084

theorem f2085 : RowForcing.Closed 14 s2085 :=
  checked [] seg2085 valid2085

theorem f2086 : RowForcing.Closed 14 s2086 :=
  checked [⟨s2085,f2085⟩] seg2086 valid2086

theorem f2087 : RowForcing.Closed 14 s2087 :=
  checked [⟨s2086,f2086⟩] seg2087 valid2087

theorem f2088 : RowForcing.Closed 14 s2088 :=
  checked [] seg2088 valid2088

theorem f2089 : RowForcing.Closed 14 s2089 :=
  checked [] seg2089 valid2089

theorem f2090 : RowForcing.Closed 14 s2090 :=
  checked [⟨s2088,f2088⟩,⟨s2089,f2089⟩] seg2090 valid2090

theorem f2091 : RowForcing.Closed 14 s2091 :=
  checked [⟨s2084,f2084⟩,⟨s2087,f2087⟩,⟨s2090,f2090⟩] seg2091 valid2091

theorem f2092 : RowForcing.Closed 14 s2092 :=
  checked [⟨s2084,f2084⟩,⟨s2091,f2091⟩] seg2092 valid2092

theorem f2093 : RowForcing.Closed 14 s2093 :=
  checked [] seg2093 valid2093

theorem f2094 : RowForcing.Closed 14 s2094 :=
  checked [⟨s2093,f2093⟩] seg2094 valid2094

theorem f2095 : RowForcing.Closed 14 s2095 :=
  checked [⟨s2094,f2094⟩] seg2095 valid2095

theorem f2096 : RowForcing.Closed 14 s2096 :=
  checked [] seg2096 valid2096

theorem f2097 : RowForcing.Closed 14 s2097 :=
  checked [⟨s2096,f2096⟩] seg2097 valid2097

theorem f2098 : RowForcing.Closed 14 s2098 :=
  checked [⟨s2095,f2095⟩,⟨s2097,f2097⟩] seg2098 valid2098

theorem f2099 : RowForcing.Closed 14 s2099 :=
  checked [⟨s2098,f2098⟩] seg2099 valid2099

theorem f2100 : RowForcing.Closed 14 s2100 :=
  checked [⟨s2099,f2099⟩] seg2100 valid2100

theorem f2101 : RowForcing.Closed 14 s2101 :=
  checked [] seg2101 valid2101

theorem f2102 : RowForcing.Closed 14 s2102 :=
  checked [⟨s2101,f2101⟩] seg2102 valid2102

theorem f2103 : RowForcing.Closed 14 s2103 :=
  checked [⟨s2102,f2102⟩] seg2103 valid2103

theorem f2104 : RowForcing.Closed 14 s2104 :=
  checked [] seg2104 valid2104

theorem f2105 : RowForcing.Closed 14 s2105 :=
  checked [⟨s2104,f2104⟩] seg2105 valid2105

theorem f2106 : RowForcing.Closed 14 s2106 :=
  checked [⟨s2103,f2103⟩,⟨s2105,f2105⟩] seg2106 valid2106

theorem f2107 : RowForcing.Closed 14 s2107 :=
  checked [⟨s2100,f2100⟩,⟨s2106,f2106⟩] seg2107 valid2107

theorem f2108 : RowForcing.Closed 14 s2108 :=
  checked [⟨s2100,f2100⟩,⟨s2107,f2107⟩] seg2108 valid2108

theorem f2109 : RowForcing.Closed 14 s2109 :=
  checked [⟨s2108,f2108⟩] seg2109 valid2109

theorem f2110 : RowForcing.Closed 14 s2110 :=
  checked [⟨s986,f986⟩] seg2110 valid2110

theorem f2111 : RowForcing.Closed 14 s2111 :=
  checked [⟨s323,f323⟩] seg2111 valid2111

theorem f2112 : RowForcing.Closed 14 s2112 :=
  checked [⟨s321,f321⟩,⟨s2111,f2111⟩] seg2112 valid2112

theorem f2113 : RowForcing.Closed 14 s2113 :=
  checked [⟨s2110,f2110⟩,⟨s2112,f2112⟩] seg2113 valid2113

theorem f2114 : RowForcing.Closed 14 s2114 :=
  checked [⟨s2109,f2109⟩,⟨s332,f332⟩,⟨s2110,f2110⟩,⟨s2113,f2113⟩,⟨s986,f986⟩] seg2114 valid2114

theorem f2115 : RowForcing.Closed 14 s2115 :=
  checked [⟨s2065,f2065⟩,⟨s2092,f2092⟩,⟨s2114,f2114⟩] seg2115 valid2115

theorem f2116 : RowForcing.Closed 14 s2116 :=
  checked [⟨s840,f840⟩,⟨s1309,f1309⟩] seg2116 valid2116

theorem f2117 : RowForcing.Closed 14 s2117 :=
  checked [⟨s1363,f1363⟩,⟨s19,f19⟩,⟨s839,f839⟩,⟨s840,f840⟩,⟨s17,f17⟩,⟨s1540,f1540⟩,⟨s1309,f1309⟩,⟨s2116,f2116⟩] seg2117 valid2117

theorem f2118 : RowForcing.Closed 14 s2118 :=
  checked [⟨s2117,f2117⟩,⟨s1363,f1363⟩,⟨s933,f933⟩] seg2118 valid2118

theorem f2119 : RowForcing.Closed 14 s2119 :=
  checked [⟨s834,f834⟩,⟨s18,f18⟩,⟨s835,f835⟩,⟨s836,f836⟩,⟨s2118,f2118⟩] seg2119 valid2119

theorem f2120 : RowForcing.Closed 14 s2120 :=
  checked [⟨s305,f305⟩,⟨s313,f313⟩,⟨s827,f827⟩,⟨s833,f833⟩,⟨s2119,f2119⟩] seg2120 valid2120

theorem f2121 : RowForcing.Closed 14 s2121 :=
  checked [] seg2121 valid2121

theorem f2122 : RowForcing.Closed 14 s2122 :=
  checked [⟨s265,f265⟩,⟨s2121,f2121⟩] seg2122 valid2122

theorem f2123 : RowForcing.Closed 14 s2123 :=
  checked [] seg2123 valid2123

theorem f2124 : RowForcing.Closed 14 s2124 :=
  checked [⟨s2123,f2123⟩] seg2124 valid2124

theorem f2125 : RowForcing.Closed 14 s2125 :=
  checked [⟨s2122,f2122⟩,⟨s821,f821⟩,⟨s2124,f2124⟩,⟨s819,f819⟩] seg2125 valid2125

theorem f2126 : RowForcing.Closed 14 s2126 :=
  checked [⟨s278,f278⟩,⟨s280,f280⟩,⟨s2125,f2125⟩] seg2126 valid2126

theorem f2127 : RowForcing.Closed 14 s2127 :=
  checked [⟨s259,f259⟩,⟨s263,f263⟩,⟨s816,f816⟩,⟨s2126,f2126⟩] seg2127 valid2127

theorem f2128 : RowForcing.Closed 14 s2128 :=
  checked [⟨s266,f266⟩,⟨s545,f545⟩,⟨s2127,f2127⟩] seg2128 valid2128

theorem f2129 : RowForcing.Closed 14 s2129 :=
  checked [⟨s259,f259⟩,⟨s271,f271⟩,⟨s2128,f2128⟩] seg2129 valid2129

theorem f2130 : RowForcing.Closed 14 s2130 :=
  checked [] seg2130 valid2130

theorem f2131 : RowForcing.Closed 14 s2131 :=
  checked [⟨s2130,f2130⟩] seg2131 valid2131

theorem f2132 : RowForcing.Closed 14 s2132 :=
  checked [⟨s2131,f2131⟩] seg2132 valid2132

theorem f2133 : RowForcing.Closed 14 s2133 :=
  checked [] seg2133 valid2133

theorem f2134 : RowForcing.Closed 14 s2134 :=
  checked [⟨s2133,f2133⟩] seg2134 valid2134

theorem f2135 : RowForcing.Closed 14 s2135 :=
  checked [⟨s2132,f2132⟩,⟨s2134,f2134⟩] seg2135 valid2135

theorem f2136 : RowForcing.Closed 14 s2136 :=
  checked [⟨s2135,f2135⟩] seg2136 valid2136

theorem f2137 : RowForcing.Closed 14 s2137 :=
  checked [⟨s2136,f2136⟩] seg2137 valid2137

theorem f2138 : RowForcing.Closed 14 s2138 :=
  checked [⟨s2137,f2137⟩] seg2138 valid2138

theorem f2139 : RowForcing.Closed 14 s2139 :=
  checked [] seg2139 valid2139

theorem f2140 : RowForcing.Closed 14 s2140 :=
  checked [] seg2140 valid2140

theorem f2141 : RowForcing.Closed 14 s2141 :=
  checked [⟨s2140,f2140⟩] seg2141 valid2141

theorem f2142 : RowForcing.Closed 14 s2142 :=
  checked [⟨s2141,f2141⟩] seg2142 valid2142

theorem f2143 : RowForcing.Closed 14 s2143 :=
  checked [] seg2143 valid2143

theorem f2144 : RowForcing.Closed 14 s2144 :=
  checked [⟨s2143,f2143⟩] seg2144 valid2144

theorem f2145 : RowForcing.Closed 14 s2145 :=
  checked [⟨s2142,f2142⟩,⟨s2144,f2144⟩] seg2145 valid2145

theorem f2146 : RowForcing.Closed 14 s2146 :=
  checked [⟨s2139,f2139⟩,⟨s2145,f2145⟩] seg2146 valid2146

theorem f2147 : RowForcing.Closed 14 s2147 :=
  checked [⟨s2146,f2146⟩] seg2147 valid2147

theorem f2148 : RowForcing.Closed 14 s2148 :=
  checked [⟨s2147,f2147⟩] seg2148 valid2148

theorem f2149 : RowForcing.Closed 14 s2149 :=
  checked [⟨s2148,f2148⟩] seg2149 valid2149

theorem f2150 : RowForcing.Closed 14 s2150 :=
  checked [⟨s2149,f2149⟩] seg2150 valid2150

theorem f2151 : RowForcing.Closed 14 s2151 :=
  checked [] seg2151 valid2151

theorem f2152 : RowForcing.Closed 14 s2152 :=
  checked [] seg2152 valid2152

theorem f2153 : RowForcing.Closed 14 s2153 :=
  checked [⟨s2152,f2152⟩] seg2153 valid2153

theorem f2154 : RowForcing.Closed 14 s2154 :=
  checked [⟨s2153,f2153⟩] seg2154 valid2154

theorem f2155 : RowForcing.Closed 14 s2155 :=
  checked [] seg2155 valid2155

theorem f2156 : RowForcing.Closed 14 s2156 :=
  checked [⟨s2155,f2155⟩] seg2156 valid2156

theorem f2157 : RowForcing.Closed 14 s2157 :=
  checked [⟨s2154,f2154⟩,⟨s2156,f2156⟩] seg2157 valid2157

theorem f2158 : RowForcing.Closed 14 s2158 :=
  checked [⟨s2151,f2151⟩,⟨s2157,f2157⟩] seg2158 valid2158

theorem f2159 : RowForcing.Closed 14 s2159 :=
  checked [⟨s2158,f2158⟩] seg2159 valid2159

theorem f2160 : RowForcing.Closed 14 s2160 :=
  checked [⟨s2159,f2159⟩] seg2160 valid2160

theorem f2161 : RowForcing.Closed 14 s2161 :=
  checked [⟨s2159,f2159⟩,⟨s2160,f2160⟩,⟨s244,f244⟩] seg2161 valid2161

theorem f2162 : RowForcing.Closed 14 s2162 :=
  checked [⟨s244,f244⟩,⟨s2150,f2150⟩,⟨s2161,f2161⟩] seg2162 valid2162

theorem f2163 : RowForcing.Closed 14 s2163 :=
  checked [⟨s2138,f2138⟩,⟨s2162,f2162⟩] seg2163 valid2163

end ErdosGyarfas.Rows.K14
