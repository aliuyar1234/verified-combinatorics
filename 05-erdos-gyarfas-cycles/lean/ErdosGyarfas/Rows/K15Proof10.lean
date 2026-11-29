import ErdosGyarfas.Rows.K15Data10
import ErdosGyarfas.Rows.K15Proof9

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1949 : RowForcing.Closed 15 s1949 :=
  checked [⟨s1945,f1945⟩] seg1949 valid1949

theorem f1950 : RowForcing.Closed 15 s1950 :=
  checked [⟨s1948,f1948⟩,⟨s1949,f1949⟩] seg1950 valid1950

theorem f1951 : RowForcing.Closed 15 s1951 :=
  checked [⟨s1946,f1946⟩,⟨s1950,f1950⟩] seg1951 valid1951

theorem f1952 : RowForcing.Closed 15 s1952 :=
  checked [⟨s1951,f1951⟩] seg1952 valid1952

theorem f1953 : RowForcing.Closed 15 s1953 :=
  checked [⟨s1952,f1952⟩] seg1953 valid1953

theorem f1954 : RowForcing.Closed 15 s1954 :=
  checked [⟨s1953,f1953⟩] seg1954 valid1954

theorem f1955 : RowForcing.Closed 15 s1955 :=
  checked [⟨s1945,f1945⟩] seg1955 valid1955

theorem f1956 : RowForcing.Closed 15 s1956 :=
  checked [⟨s1954,f1954⟩,⟨s1955,f1955⟩] seg1956 valid1956

theorem f1957 : RowForcing.Closed 15 s1957 :=
  checked [⟨s1867,f1867⟩,⟨s1945,f1945⟩,⟨s1875,f1875⟩,⟨s1956,f1956⟩] seg1957 valid1957

theorem f1958 : RowForcing.Closed 15 s1958 :=
  checked [⟨s1929,f1929⟩,⟨s1640,f1640⟩,⟨s1957,f1957⟩] seg1958 valid1958

theorem f1959 : RowForcing.Closed 15 s1959 :=
  checked [⟨s1929,f1929⟩,⟨s1640,f1640⟩,⟨s1958,f1958⟩] seg1959 valid1959

theorem f1960 : RowForcing.Closed 15 s1960 :=
  checked [] seg1960 valid1960

theorem f1961 : RowForcing.Closed 15 s1961 :=
  checked [⟨s1794,f1794⟩,⟨s1875,f1875⟩,⟨s1960,f1960⟩] seg1961 valid1961

theorem f1962 : RowForcing.Closed 15 s1962 :=
  checked [⟨s1961,f1961⟩] seg1962 valid1962

theorem f1963 : RowForcing.Closed 15 s1963 :=
  checked [⟨s1794,f1794⟩,⟨s1867,f1867⟩,⟨s1962,f1962⟩] seg1963 valid1963

theorem f1964 : RowForcing.Closed 15 s1964 :=
  checked [⟨s1963,f1963⟩] seg1964 valid1964

theorem f1965 : RowForcing.Closed 15 s1965 :=
  checked [] seg1965 valid1965

theorem f1966 : RowForcing.Closed 15 s1966 :=
  checked [⟨s1965,f1965⟩] seg1966 valid1966

theorem f1967 : RowForcing.Closed 15 s1967 :=
  checked [⟨s1966,f1966⟩] seg1967 valid1967

theorem f1968 : RowForcing.Closed 15 s1968 :=
  checked [⟨s1967,f1967⟩] seg1968 valid1968

theorem f1969 : RowForcing.Closed 15 s1969 :=
  checked [⟨s1968,f1968⟩] seg1969 valid1969

theorem f1970 : RowForcing.Closed 15 s1970 :=
  checked [⟨s1969,f1969⟩] seg1970 valid1970

theorem f1971 : RowForcing.Closed 15 s1971 :=
  checked [⟨s1970,f1970⟩] seg1971 valid1971

theorem f1972 : RowForcing.Closed 15 s1972 :=
  checked [⟨s1964,f1964⟩,⟨s1971,f1971⟩] seg1972 valid1972

theorem f1973 : RowForcing.Closed 15 s1973 :=
  checked [⟨s1964,f1964⟩,⟨s1972,f1972⟩] seg1973 valid1973

theorem f1974 : RowForcing.Closed 15 s1974 :=
  checked [⟨s1964,f1964⟩,⟨s1973,f1973⟩] seg1974 valid1974

theorem f1975 : RowForcing.Closed 15 s1975 :=
  checked [⟨s1964,f1964⟩,⟨s1974,f1974⟩] seg1975 valid1975

theorem f1976 : RowForcing.Closed 15 s1976 :=
  checked [] seg1976 valid1976

theorem f1977 : RowForcing.Closed 15 s1977 :=
  checked [⟨s1975,f1975⟩] seg1977 valid1977

theorem f1978 : RowForcing.Closed 15 s1978 :=
  checked [⟨s1977,f1977⟩] seg1978 valid1978

theorem f1979 : RowForcing.Closed 15 s1979 :=
  checked [⟨s1975,f1975⟩] seg1979 valid1979

theorem f1980 : RowForcing.Closed 15 s1980 :=
  checked [⟨s1978,f1978⟩,⟨s1979,f1979⟩] seg1980 valid1980

theorem f1981 : RowForcing.Closed 15 s1981 :=
  checked [⟨s1976,f1976⟩,⟨s1980,f1980⟩] seg1981 valid1981

theorem f1982 : RowForcing.Closed 15 s1982 :=
  checked [⟨s1981,f1981⟩] seg1982 valid1982

theorem f1983 : RowForcing.Closed 15 s1983 :=
  checked [⟨s1982,f1982⟩] seg1983 valid1983

theorem f1984 : RowForcing.Closed 15 s1984 :=
  checked [⟨s1983,f1983⟩] seg1984 valid1984

theorem f1985 : RowForcing.Closed 15 s1985 :=
  checked [⟨s1975,f1975⟩] seg1985 valid1985

theorem f1986 : RowForcing.Closed 15 s1986 :=
  checked [⟨s1984,f1984⟩,⟨s1985,f1985⟩] seg1986 valid1986

theorem f1987 : RowForcing.Closed 15 s1987 :=
  checked [⟨s1867,f1867⟩,⟨s1975,f1975⟩,⟨s1875,f1875⟩,⟨s1986,f1986⟩] seg1987 valid1987

theorem f1988 : RowForcing.Closed 15 s1988 :=
  checked [⟨s1629,f1629⟩,⟨s1959,f1959⟩,⟨s1987,f1987⟩] seg1988 valid1988

theorem f1989 : RowForcing.Closed 15 s1989 :=
  checked [⟨s1988,f1988⟩] seg1989 valid1989

theorem f1990 : RowForcing.Closed 15 s1990 :=
  checked [⟨s1867,f1867⟩,⟨s1989,f1989⟩] seg1990 valid1990

theorem f1991 : RowForcing.Closed 15 s1991 :=
  checked [⟨s1794,f1794⟩,⟨s1867,f1867⟩,⟨s1990,f1990⟩] seg1991 valid1991

theorem f1992 : RowForcing.Closed 15 s1992 :=
  checked [⟨s1794,f1794⟩,⟨s1991,f1991⟩] seg1992 valid1992

theorem f1993 : RowForcing.Closed 15 s1993 :=
  checked [⟨s1992,f1992⟩] seg1993 valid1993

theorem f1994 : RowForcing.Closed 15 s1994 :=
  checked [⟨s1993,f1993⟩] seg1994 valid1994

theorem f1995 : RowForcing.Closed 15 s1995 :=
  checked [⟨s1988,f1988⟩] seg1995 valid1995

theorem f1996 : RowForcing.Closed 15 s1996 :=
  checked [⟨s1995,f1995⟩] seg1996 valid1996

theorem f1997 : RowForcing.Closed 15 s1997 :=
  checked [⟨s1988,f1988⟩] seg1997 valid1997

theorem f1998 : RowForcing.Closed 15 s1998 :=
  checked [⟨s1996,f1996⟩,⟨s1997,f1997⟩] seg1998 valid1998

theorem f1999 : RowForcing.Closed 15 s1999 :=
  checked [⟨s1994,f1994⟩,⟨s1996,f1996⟩,⟨s1998,f1998⟩] seg1999 valid1999

theorem f2000 : RowForcing.Closed 15 s2000 :=
  checked [⟨s1994,f1994⟩,⟨s1996,f1996⟩,⟨s1999,f1999⟩] seg2000 valid2000

theorem f2001 : RowForcing.Closed 15 s2001 :=
  checked [⟨s1994,f1994⟩,⟨s2000,f2000⟩] seg2001 valid2001

theorem f2002 : RowForcing.Closed 15 s2002 :=
  checked [⟨s1994,f1994⟩,⟨s2001,f2001⟩] seg2002 valid2002

theorem f2003 : RowForcing.Closed 15 s2003 :=
  checked [⟨s2002,f2002⟩] seg2003 valid2003

theorem f2004 : RowForcing.Closed 15 s2004 :=
  checked [] seg2004 valid2004

theorem f2005 : RowForcing.Closed 15 s2005 :=
  checked [⟨s2004,f2004⟩] seg2005 valid2005

theorem f2006 : RowForcing.Closed 15 s2006 :=
  checked [⟨s2005,f2005⟩] seg2006 valid2006

theorem f2007 : RowForcing.Closed 15 s2007 :=
  checked [⟨s2006,f2006⟩] seg2007 valid2007

theorem f2008 : RowForcing.Closed 15 s2008 :=
  checked [⟨s2007,f2007⟩] seg2008 valid2008

theorem f2009 : RowForcing.Closed 15 s2009 :=
  checked [⟨s2008,f2008⟩] seg2009 valid2009

theorem f2010 : RowForcing.Closed 15 s2010 :=
  checked [⟨s2009,f2009⟩] seg2010 valid2010

theorem f2011 : RowForcing.Closed 15 s2011 :=
  checked [⟨s2010,f2010⟩] seg2011 valid2011

theorem f2012 : RowForcing.Closed 15 s2012 :=
  checked [⟨s2011,f2011⟩] seg2012 valid2012

theorem f2013 : RowForcing.Closed 15 s2013 :=
  checked [] seg2013 valid2013

theorem f2014 : RowForcing.Closed 15 s2014 :=
  checked [⟨s2013,f2013⟩] seg2014 valid2014

theorem f2015 : RowForcing.Closed 15 s2015 :=
  checked [⟨s2014,f2014⟩] seg2015 valid2015

theorem f2016 : RowForcing.Closed 15 s2016 :=
  checked [⟨s2015,f2015⟩] seg2016 valid2016

theorem f2017 : RowForcing.Closed 15 s2017 :=
  checked [⟨s2016,f2016⟩] seg2017 valid2017

theorem f2018 : RowForcing.Closed 15 s2018 :=
  checked [⟨s2017,f2017⟩] seg2018 valid2018

theorem f2019 : RowForcing.Closed 15 s2019 :=
  checked [⟨s2018,f2018⟩] seg2019 valid2019

theorem f2020 : RowForcing.Closed 15 s2020 :=
  checked [⟨s2012,f2012⟩,⟨s2019,f2019⟩] seg2020 valid2020

theorem f2021 : RowForcing.Closed 15 s2021 :=
  checked [⟨s2003,f2003⟩,⟨s2020,f2020⟩] seg2021 valid2021

theorem f2022 : RowForcing.Closed 15 s2022 :=
  checked [⟨s2021,f2021⟩] seg2022 valid2022

theorem f2023 : RowForcing.Closed 15 s2023 :=
  checked [] seg2023 valid2023

theorem f2024 : RowForcing.Closed 15 s2024 :=
  checked [⟨s1988,f1988⟩] seg2024 valid2024

theorem f2025 : RowForcing.Closed 15 s2025 :=
  checked [⟨s2024,f2024⟩] seg2025 valid2025

theorem f2026 : RowForcing.Closed 15 s2026 :=
  checked [⟨s1988,f1988⟩] seg2026 valid2026

theorem f2027 : RowForcing.Closed 15 s2027 :=
  checked [⟨s2025,f2025⟩,⟨s2026,f2026⟩] seg2027 valid2027

theorem f2028 : RowForcing.Closed 15 s2028 :=
  checked [⟨s2023,f2023⟩,⟨s2027,f2027⟩] seg2028 valid2028

theorem f2029 : RowForcing.Closed 15 s2029 :=
  checked [⟨s2028,f2028⟩] seg2029 valid2029

theorem f2030 : RowForcing.Closed 15 s2030 :=
  checked [⟨s2029,f2029⟩] seg2030 valid2030

theorem f2031 : RowForcing.Closed 15 s2031 :=
  checked [⟨s2030,f2030⟩] seg2031 valid2031

theorem f2032 : RowForcing.Closed 15 s2032 :=
  checked [⟨s1988,f1988⟩] seg2032 valid2032

theorem f2033 : RowForcing.Closed 15 s2033 :=
  checked [⟨s2031,f2031⟩,⟨s2032,f2032⟩] seg2033 valid2033

theorem f2034 : RowForcing.Closed 15 s2034 :=
  checked [⟨s2022,f2022⟩,⟨s1640,f1640⟩,⟨s2033,f2033⟩] seg2034 valid2034

theorem f2035 : RowForcing.Closed 15 s2035 :=
  checked [⟨s2022,f2022⟩,⟨s1640,f1640⟩,⟨s2034,f2034⟩] seg2035 valid2035

theorem f2036 : RowForcing.Closed 15 s2036 :=
  checked [] seg2036 valid2036

theorem f2037 : RowForcing.Closed 15 s2037 :=
  checked [⟨s1988,f1988⟩] seg2037 valid2037

theorem f2038 : RowForcing.Closed 15 s2038 :=
  checked [⟨s2037,f2037⟩] seg2038 valid2038

theorem f2039 : RowForcing.Closed 15 s2039 :=
  checked [⟨s1988,f1988⟩] seg2039 valid2039

theorem f2040 : RowForcing.Closed 15 s2040 :=
  checked [⟨s2038,f2038⟩,⟨s2039,f2039⟩] seg2040 valid2040

theorem f2041 : RowForcing.Closed 15 s2041 :=
  checked [⟨s2036,f2036⟩,⟨s2040,f2040⟩] seg2041 valid2041

theorem f2042 : RowForcing.Closed 15 s2042 :=
  checked [⟨s2041,f2041⟩] seg2042 valid2042

theorem f2043 : RowForcing.Closed 15 s2043 :=
  checked [⟨s2042,f2042⟩] seg2043 valid2043

theorem f2044 : RowForcing.Closed 15 s2044 :=
  checked [⟨s2043,f2043⟩] seg2044 valid2044

theorem f2045 : RowForcing.Closed 15 s2045 :=
  checked [⟨s1988,f1988⟩] seg2045 valid2045

theorem f2046 : RowForcing.Closed 15 s2046 :=
  checked [⟨s2044,f2044⟩,⟨s2045,f2045⟩] seg2046 valid2046

theorem f2047 : RowForcing.Closed 15 s2047 :=
  checked [⟨s1629,f1629⟩,⟨s2035,f2035⟩,⟨s2046,f2046⟩] seg2047 valid2047

theorem f2048 : RowForcing.Closed 15 s2048 :=
  checked [⟨s1867,f1867⟩,⟨s1988,f1988⟩,⟨s1875,f1875⟩,⟨s2047,f2047⟩] seg2048 valid2048

theorem f2049 : RowForcing.Closed 15 s2049 :=
  checked [⟨s1867,f1867⟩,⟨s1875,f1875⟩,⟨s1988,f1988⟩,⟨s2048,f2048⟩] seg2049 valid2049

theorem f2050 : RowForcing.Closed 15 s2050 :=
  checked [⟨s1867,f1867⟩,⟨s1875,f1875⟩,⟨s2049,f2049⟩] seg2050 valid2050

theorem f2051 : RowForcing.Closed 15 s2051 :=
  checked [⟨s1794,f1794⟩,⟨s1867,f1867⟩,⟨s2050,f2050⟩] seg2051 valid2051

theorem f2052 : RowForcing.Closed 15 s2052 :=
  checked [⟨s1867,f1867⟩,⟨s2051,f2051⟩] seg2052 valid2052

theorem f2053 : RowForcing.Closed 15 s2053 :=
  checked [⟨s1794,f1794⟩,⟨s2052,f2052⟩] seg2053 valid2053

theorem f2054 : RowForcing.Closed 15 s2054 :=
  checked [⟨s2053,f2053⟩] seg2054 valid2054

theorem f2055 : RowForcing.Closed 15 s2055 :=
  checked [⟨s2054,f2054⟩] seg2055 valid2055

theorem f2056 : RowForcing.Closed 15 s2056 :=
  checked [] seg2056 valid2056

theorem f2057 : RowForcing.Closed 15 s2057 :=
  checked [⟨s2056,f2056⟩] seg2057 valid2057

theorem f2058 : RowForcing.Closed 15 s2058 :=
  checked [⟨s2057,f2057⟩] seg2058 valid2058

theorem f2059 : RowForcing.Closed 15 s2059 :=
  checked [⟨s2058,f2058⟩] seg2059 valid2059

theorem f2060 : RowForcing.Closed 15 s2060 :=
  checked [] seg2060 valid2060

theorem f2061 : RowForcing.Closed 15 s2061 :=
  checked [⟨s2060,f2060⟩] seg2061 valid2061

theorem f2062 : RowForcing.Closed 15 s2062 :=
  checked [⟨s2059,f2059⟩,⟨s2061,f2061⟩] seg2062 valid2062

theorem f2063 : RowForcing.Closed 15 s2063 :=
  checked [⟨s2055,f2055⟩,⟨s2062,f2062⟩] seg2063 valid2063

theorem f2064 : RowForcing.Closed 15 s2064 :=
  checked [⟨s2055,f2055⟩,⟨s2063,f2063⟩] seg2064 valid2064

theorem f2065 : RowForcing.Closed 15 s2065 :=
  checked [⟨s2064,f2064⟩] seg2065 valid2065

theorem f2066 : RowForcing.Closed 15 s2066 :=
  checked [] seg2066 valid2066

theorem f2067 : RowForcing.Closed 15 s2067 :=
  checked [⟨s2066,f2066⟩] seg2067 valid2067

theorem f2068 : RowForcing.Closed 15 s2068 :=
  checked [⟨s2067,f2067⟩] seg2068 valid2068

theorem f2069 : RowForcing.Closed 15 s2069 :=
  checked [⟨s2068,f2068⟩] seg2069 valid2069

theorem f2070 : RowForcing.Closed 15 s2070 :=
  checked [⟨s2069,f2069⟩] seg2070 valid2070

theorem f2071 : RowForcing.Closed 15 s2071 :=
  checked [⟨s2070,f2070⟩] seg2071 valid2071

theorem f2072 : RowForcing.Closed 15 s2072 :=
  checked [⟨s2071,f2071⟩] seg2072 valid2072

theorem f2073 : RowForcing.Closed 15 s2073 :=
  checked [⟨s2072,f2072⟩] seg2073 valid2073

theorem f2074 : RowForcing.Closed 15 s2074 :=
  checked [⟨s2073,f2073⟩] seg2074 valid2074

theorem f2075 : RowForcing.Closed 15 s2075 :=
  checked [] seg2075 valid2075

theorem f2076 : RowForcing.Closed 15 s2076 :=
  checked [⟨s2075,f2075⟩] seg2076 valid2076

theorem f2077 : RowForcing.Closed 15 s2077 :=
  checked [⟨s2076,f2076⟩] seg2077 valid2077

theorem f2078 : RowForcing.Closed 15 s2078 :=
  checked [⟨s2077,f2077⟩] seg2078 valid2078

theorem f2079 : RowForcing.Closed 15 s2079 :=
  checked [⟨s2078,f2078⟩] seg2079 valid2079

theorem f2080 : RowForcing.Closed 15 s2080 :=
  checked [⟨s2079,f2079⟩] seg2080 valid2080

theorem f2081 : RowForcing.Closed 15 s2081 :=
  checked [⟨s2080,f2080⟩] seg2081 valid2081

theorem f2082 : RowForcing.Closed 15 s2082 :=
  checked [⟨s2074,f2074⟩,⟨s2081,f2081⟩] seg2082 valid2082

theorem f2083 : RowForcing.Closed 15 s2083 :=
  checked [⟨s2065,f2065⟩,⟨s2082,f2082⟩] seg2083 valid2083

theorem f2084 : RowForcing.Closed 15 s2084 :=
  checked [⟨s2083,f2083⟩] seg2084 valid2084

theorem f2085 : RowForcing.Closed 15 s2085 :=
  checked [] seg2085 valid2085

theorem f2086 : RowForcing.Closed 15 s2086 :=
  checked [] seg2086 valid2086

end ErdosGyarfas.Rows.K15
