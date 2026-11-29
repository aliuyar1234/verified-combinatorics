import ErdosGyarfas.Rows.K16Data6
import ErdosGyarfas.Rows.K16Proof5

namespace ErdosGyarfas.Rows.K16
open PackedForcing
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1994 : PackedForcing.Closed 16 s1994 :=
  checked [⟨s1993,f1993⟩] seg1994 valid1994

theorem f1995 : PackedForcing.Closed 16 s1995 :=
  checked [⟨s1994,f1994⟩] seg1995 valid1995

theorem f1996 : PackedForcing.Closed 16 s1996 :=
  checked [] seg1996 valid1996

theorem f1997 : PackedForcing.Closed 16 s1997 :=
  checked [⟨s1996,f1996⟩] seg1997 valid1997

theorem f1998 : PackedForcing.Closed 16 s1998 :=
  checked [⟨s1997,f1997⟩] seg1998 valid1998

theorem f1999 : PackedForcing.Closed 16 s1999 :=
  checked [⟨s1998,f1998⟩] seg1999 valid1999

theorem f2000 : PackedForcing.Closed 16 s2000 :=
  checked [] seg2000 valid2000

theorem f2001 : PackedForcing.Closed 16 s2001 :=
  checked [] seg2001 valid2001

theorem f2002 : PackedForcing.Closed 16 s2002 :=
  checked [⟨s2001,f2001⟩] seg2002 valid2002

theorem f2003 : PackedForcing.Closed 16 s2003 :=
  checked [⟨s1999,f1999⟩,⟨s2002,f2002⟩] seg2003 valid2003

theorem f2004 : PackedForcing.Closed 16 s2004 :=
  checked [⟨s1995,f1995⟩,⟨s2003,f2003⟩] seg2004 valid2004

theorem f2005 : PackedForcing.Closed 16 s2005 :=
  checked [⟨s2004,f2004⟩] seg2005 valid2005

theorem f2006 : PackedForcing.Closed 16 s2006 :=
  checked [⟨s1995,f1995⟩,⟨s2005,f2005⟩] seg2006 valid2006

theorem f2007 : PackedForcing.Closed 16 s2007 :=
  checked [⟨s2000,f2000⟩,⟨s2006,f2006⟩] seg2007 valid2007

theorem f2008 : PackedForcing.Closed 16 s2008 :=
  checked [⟨s2007,f2007⟩] seg2008 valid2008

theorem f2009 : PackedForcing.Closed 16 s2009 :=
  checked [⟨s1999,f1999⟩,⟨s2007,f2007⟩,⟨s2008,f2008⟩] seg2009 valid2009

theorem f2010 : PackedForcing.Closed 16 s2010 :=
  checked [⟨s1999,f1999⟩,⟨s2009,f2009⟩] seg2010 valid2010

theorem f2011 : PackedForcing.Closed 16 s2011 :=
  checked [⟨s1995,f1995⟩,⟨s1999,f1999⟩,⟨s2010,f2010⟩] seg2011 valid2011

theorem f2012 : PackedForcing.Closed 16 s2012 :=
  checked [⟨s1999,f1999⟩,⟨s2011,f2011⟩] seg2012 valid2012

theorem f2013 : PackedForcing.Closed 16 s2013 :=
  checked [⟨s1995,f1995⟩,⟨s2012,f2012⟩] seg2013 valid2013

theorem f2014 : PackedForcing.Closed 16 s2014 :=
  checked [⟨s2013,f2013⟩] seg2014 valid2014

theorem f2015 : PackedForcing.Closed 16 s2015 :=
  checked [⟨s2014,f2014⟩] seg2015 valid2015

theorem f2016 : PackedForcing.Closed 16 s2016 :=
  checked [] seg2016 valid2016

theorem f2017 : PackedForcing.Closed 16 s2017 :=
  checked [⟨s2016,f2016⟩] seg2017 valid2017

theorem f2018 : PackedForcing.Closed 16 s2018 :=
  checked [⟨s2017,f2017⟩] seg2018 valid2018

theorem f2019 : PackedForcing.Closed 16 s2019 :=
  checked [⟨s2018,f2018⟩] seg2019 valid2019

theorem f2020 : PackedForcing.Closed 16 s2020 :=
  checked [] seg2020 valid2020

theorem f2021 : PackedForcing.Closed 16 s2021 :=
  checked [] seg2021 valid2021

theorem f2022 : PackedForcing.Closed 16 s2022 :=
  checked [⟨s2021,f2021⟩] seg2022 valid2022

theorem f2023 : PackedForcing.Closed 16 s2023 :=
  checked [⟨s2019,f2019⟩,⟨s2022,f2022⟩] seg2023 valid2023

theorem f2024 : PackedForcing.Closed 16 s2024 :=
  checked [⟨s2015,f2015⟩,⟨s2023,f2023⟩] seg2024 valid2024

theorem f2025 : PackedForcing.Closed 16 s2025 :=
  checked [⟨s2024,f2024⟩] seg2025 valid2025

theorem f2026 : PackedForcing.Closed 16 s2026 :=
  checked [⟨s2015,f2015⟩,⟨s2025,f2025⟩] seg2026 valid2026

theorem f2027 : PackedForcing.Closed 16 s2027 :=
  checked [⟨s2020,f2020⟩,⟨s2026,f2026⟩] seg2027 valid2027

theorem f2028 : PackedForcing.Closed 16 s2028 :=
  checked [⟨s2027,f2027⟩] seg2028 valid2028

theorem f2029 : PackedForcing.Closed 16 s2029 :=
  checked [⟨s2019,f2019⟩,⟨s2027,f2027⟩,⟨s2028,f2028⟩] seg2029 valid2029

theorem f2030 : PackedForcing.Closed 16 s2030 :=
  checked [⟨s2019,f2019⟩,⟨s2029,f2029⟩] seg2030 valid2030

theorem f2031 : PackedForcing.Closed 16 s2031 :=
  checked [⟨s2015,f2015⟩,⟨s2019,f2019⟩,⟨s2030,f2030⟩] seg2031 valid2031

theorem f2032 : PackedForcing.Closed 16 s2032 :=
  checked [⟨s2019,f2019⟩,⟨s2031,f2031⟩] seg2032 valid2032

theorem f2033 : PackedForcing.Closed 16 s2033 :=
  checked [⟨s2015,f2015⟩,⟨s2019,f2019⟩,⟨s2032,f2032⟩] seg2033 valid2033

theorem f2034 : PackedForcing.Closed 16 s2034 :=
  checked [⟨s2019,f2019⟩,⟨s2033,f2033⟩] seg2034 valid2034

theorem f2035 : PackedForcing.Closed 16 s2035 :=
  checked [⟨s2019,f2019⟩,⟨s2034,f2034⟩] seg2035 valid2035

theorem f2036 : PackedForcing.Closed 16 s2036 :=
  checked [⟨s2015,f2015⟩,⟨s2035,f2035⟩] seg2036 valid2036

theorem f2037 : PackedForcing.Closed 16 s2037 :=
  checked [⟨s2015,f2015⟩,⟨s2036,f2036⟩] seg2037 valid2037

theorem f2038 : PackedForcing.Closed 16 s2038 :=
  checked [⟨s2037,f2037⟩] seg2038 valid2038

theorem f2039 : PackedForcing.Closed 16 s2039 :=
  checked [⟨s2038,f2038⟩] seg2039 valid2039

theorem f2040 : PackedForcing.Closed 16 s2040 :=
  checked [] seg2040 valid2040

theorem f2041 : PackedForcing.Closed 16 s2041 :=
  checked [⟨s2040,f2040⟩] seg2041 valid2041

theorem f2042 : PackedForcing.Closed 16 s2042 :=
  checked [⟨s2041,f2041⟩] seg2042 valid2042

theorem f2043 : PackedForcing.Closed 16 s2043 :=
  checked [⟨s2042,f2042⟩] seg2043 valid2043

theorem f2044 : PackedForcing.Closed 16 s2044 :=
  checked [⟨s2043,f2043⟩] seg2044 valid2044

theorem f2045 : PackedForcing.Closed 16 s2045 :=
  checked [] seg2045 valid2045

theorem f2046 : PackedForcing.Closed 16 s2046 :=
  checked [⟨s2045,f2045⟩] seg2046 valid2046

theorem f2047 : PackedForcing.Closed 16 s2047 :=
  checked [⟨s2046,f2046⟩] seg2047 valid2047

theorem f2048 : PackedForcing.Closed 16 s2048 :=
  checked [⟨s2044,f2044⟩,⟨s2047,f2047⟩] seg2048 valid2048

theorem f2049 : PackedForcing.Closed 16 s2049 :=
  checked [⟨s2039,f2039⟩,⟨s2048,f2048⟩] seg2049 valid2049

theorem f2050 : PackedForcing.Closed 16 s2050 :=
  checked [] seg2050 valid2050

theorem f2051 : PackedForcing.Closed 16 s2051 :=
  checked [⟨s2050,f2050⟩] seg2051 valid2051

theorem f2052 : PackedForcing.Closed 16 s2052 :=
  checked [] seg2052 valid2052

theorem f2053 : PackedForcing.Closed 16 s2053 :=
  checked [⟨s2052,f2052⟩,⟨s2051,f2051⟩] seg2053 valid2053

theorem f2054 : PackedForcing.Closed 16 s2054 :=
  checked [⟨s2051,f2051⟩,⟨s2053,f2053⟩] seg2054 valid2054

theorem f2055 : PackedForcing.Closed 16 s2055 :=
  checked [⟨s2054,f2054⟩] seg2055 valid2055

theorem f2056 : PackedForcing.Closed 16 s2056 :=
  checked [⟨s2055,f2055⟩] seg2056 valid2056

theorem f2057 : PackedForcing.Closed 16 s2057 :=
  checked [] seg2057 valid2057

theorem f2058 : PackedForcing.Closed 16 s2058 :=
  checked [⟨s2057,f2057⟩] seg2058 valid2058

theorem f2059 : PackedForcing.Closed 16 s2059 :=
  checked [⟨s2058,f2058⟩] seg2059 valid2059

theorem f2060 : PackedForcing.Closed 16 s2060 :=
  checked [⟨s2059,f2059⟩] seg2060 valid2060

theorem f2061 : PackedForcing.Closed 16 s2061 :=
  checked [⟨s2060,f2060⟩] seg2061 valid2061

theorem f2062 : PackedForcing.Closed 16 s2062 :=
  checked [] seg2062 valid2062

theorem f2063 : PackedForcing.Closed 16 s2063 :=
  checked [⟨s2062,f2062⟩] seg2063 valid2063

theorem f2064 : PackedForcing.Closed 16 s2064 :=
  checked [⟨s2063,f2063⟩] seg2064 valid2064

theorem f2065 : PackedForcing.Closed 16 s2065 :=
  checked [⟨s2056,f2056⟩,⟨s2061,f2061⟩,⟨s2064,f2064⟩] seg2065 valid2065

theorem f2066 : PackedForcing.Closed 16 s2066 :=
  checked [⟨s2061,f2061⟩,⟨s2065,f2065⟩] seg2066 valid2066

theorem f2067 : PackedForcing.Closed 16 s2067 :=
  checked [⟨s2056,f2056⟩,⟨s2066,f2066⟩] seg2067 valid2067

theorem f2068 : PackedForcing.Closed 16 s2068 :=
  checked [⟨s2067,f2067⟩] seg2068 valid2068

theorem f2069 : PackedForcing.Closed 16 s2069 :=
  checked [⟨s2068,f2068⟩] seg2069 valid2069

theorem f2070 : PackedForcing.Closed 16 s2070 :=
  checked [] seg2070 valid2070

theorem f2071 : PackedForcing.Closed 16 s2071 :=
  checked [⟨s2070,f2070⟩] seg2071 valid2071

theorem f2072 : PackedForcing.Closed 16 s2072 :=
  checked [⟨s2071,f2071⟩] seg2072 valid2072

theorem f2073 : PackedForcing.Closed 16 s2073 :=
  checked [⟨s2072,f2072⟩] seg2073 valid2073

theorem f2074 : PackedForcing.Closed 16 s2074 :=
  checked [⟨s2073,f2073⟩] seg2074 valid2074

theorem f2075 : PackedForcing.Closed 16 s2075 :=
  checked [] seg2075 valid2075

theorem f2076 : PackedForcing.Closed 16 s2076 :=
  checked [⟨s2075,f2075⟩] seg2076 valid2076

theorem f2077 : PackedForcing.Closed 16 s2077 :=
  checked [⟨s2069,f2069⟩,⟨s2074,f2074⟩,⟨s2076,f2076⟩] seg2077 valid2077

theorem f2078 : PackedForcing.Closed 16 s2078 :=
  checked [⟨s2069,f2069⟩,⟨s2074,f2074⟩,⟨s2077,f2077⟩] seg2078 valid2078

theorem f2079 : PackedForcing.Closed 16 s2079 :=
  checked [⟨s2074,f2074⟩,⟨s2078,f2078⟩] seg2079 valid2079

theorem f2080 : PackedForcing.Closed 16 s2080 :=
  checked [⟨s2074,f2074⟩,⟨s2079,f2079⟩] seg2080 valid2080

theorem f2081 : PackedForcing.Closed 16 s2081 :=
  checked [⟨s2069,f2069⟩,⟨s2080,f2080⟩] seg2081 valid2081

theorem f2082 : PackedForcing.Closed 16 s2082 :=
  checked [⟨s2069,f2069⟩,⟨s2081,f2081⟩] seg2082 valid2082

theorem f2083 : PackedForcing.Closed 16 s2083 :=
  checked [⟨s2082,f2082⟩] seg2083 valid2083

theorem f2084 : PackedForcing.Closed 16 s2084 :=
  checked [] seg2084 valid2084

theorem f2085 : PackedForcing.Closed 16 s2085 :=
  checked [⟨s2084,f2084⟩] seg2085 valid2085

theorem f2086 : PackedForcing.Closed 16 s2086 :=
  checked [⟨s2085,f2085⟩] seg2086 valid2086

theorem f2087 : PackedForcing.Closed 16 s2087 :=
  checked [⟨s2083,f2083⟩,⟨s2086,f2086⟩] seg2087 valid2087

theorem f2088 : PackedForcing.Closed 16 s2088 :=
  checked [⟨s2087,f2087⟩] seg2088 valid2088

theorem f2089 : PackedForcing.Closed 16 s2089 :=
  checked [] seg2089 valid2089

theorem f2090 : PackedForcing.Closed 16 s2090 :=
  checked [] seg2090 valid2090

theorem f2091 : PackedForcing.Closed 16 s2091 :=
  checked [⟨s2090,f2090⟩] seg2091 valid2091

theorem f2092 : PackedForcing.Closed 16 s2092 :=
  checked [] seg2092 valid2092

theorem f2093 : PackedForcing.Closed 16 s2093 :=
  checked [⟨s2092,f2092⟩] seg2093 valid2093

theorem f2094 : PackedForcing.Closed 16 s2094 :=
  checked [⟨s2093,f2093⟩] seg2094 valid2094

theorem f2095 : PackedForcing.Closed 16 s2095 :=
  checked [] seg2095 valid2095

theorem f2096 : PackedForcing.Closed 16 s2096 :=
  checked [⟨s2095,f2095⟩] seg2096 valid2096

theorem f2097 : PackedForcing.Closed 16 s2097 :=
  checked [⟨s2094,f2094⟩,⟨s2096,f2096⟩] seg2097 valid2097

theorem f2098 : PackedForcing.Closed 16 s2098 :=
  checked [⟨s2097,f2097⟩] seg2098 valid2098

theorem f2099 : PackedForcing.Closed 16 s2099 :=
  checked [⟨s2098,f2098⟩] seg2099 valid2099

theorem f2100 : PackedForcing.Closed 16 s2100 :=
  checked [⟨s2099,f2099⟩] seg2100 valid2100

theorem f2101 : PackedForcing.Closed 16 s2101 :=
  checked [⟨s2100,f2100⟩] seg2101 valid2101

theorem f2102 : PackedForcing.Closed 16 s2102 :=
  checked [⟨s2101,f2101⟩] seg2102 valid2102

theorem f2103 : PackedForcing.Closed 16 s2103 :=
  checked [⟨s2089,f2089⟩,⟨s726,f726⟩,⟨s2091,f2091⟩,⟨s2101,f2101⟩,⟨s2102,f2102⟩] seg2103 valid2103

theorem f2104 : PackedForcing.Closed 16 s2104 :=
  checked [⟨s1985,f1985⟩,⟨s2049,f2049⟩,⟨s2088,f2088⟩,⟨s2103,f2103⟩] seg2104 valid2104

theorem f2105 : PackedForcing.Closed 16 s2105 :=
  checked [] seg2105 valid2105

theorem f2106 : PackedForcing.Closed 16 s2106 :=
  checked [⟨s2105,f2105⟩] seg2106 valid2106

theorem f2107 : PackedForcing.Closed 16 s2107 :=
  checked [⟨s2106,f2106⟩] seg2107 valid2107

theorem f2108 : PackedForcing.Closed 16 s2108 :=
  checked [⟨s2107,f2107⟩] seg2108 valid2108

theorem f2109 : PackedForcing.Closed 16 s2109 :=
  checked [⟨s2108,f2108⟩] seg2109 valid2109

theorem f2110 : PackedForcing.Closed 16 s2110 :=
  checked [⟨s2109,f2109⟩] seg2110 valid2110

theorem f2111 : PackedForcing.Closed 16 s2111 :=
  checked [⟨s2110,f2110⟩] seg2111 valid2111

theorem f2112 : PackedForcing.Closed 16 s2112 :=
  checked [⟨s2111,f2111⟩] seg2112 valid2112

theorem f2113 : PackedForcing.Closed 16 s2113 :=
  checked [⟨s2112,f2112⟩] seg2113 valid2113

theorem f2114 : PackedForcing.Closed 16 s2114 :=
  checked [⟨s2113,f2113⟩] seg2114 valid2114

theorem f2115 : PackedForcing.Closed 16 s2115 :=
  checked [] seg2115 valid2115

theorem f2116 : PackedForcing.Closed 16 s2116 :=
  checked [⟨s2115,f2115⟩] seg2116 valid2116

theorem f2117 : PackedForcing.Closed 16 s2117 :=
  checked [⟨s2116,f2116⟩] seg2117 valid2117

theorem f2118 : PackedForcing.Closed 16 s2118 :=
  checked [] seg2118 valid2118

theorem f2119 : PackedForcing.Closed 16 s2119 :=
  checked [⟨s2118,f2118⟩] seg2119 valid2119

theorem f2120 : PackedForcing.Closed 16 s2120 :=
  checked [⟨s2117,f2117⟩,⟨s2119,f2119⟩] seg2120 valid2120

theorem f2121 : PackedForcing.Closed 16 s2121 :=
  checked [⟨s2120,f2120⟩] seg2121 valid2121

theorem f2122 : PackedForcing.Closed 16 s2122 :=
  checked [⟨s2121,f2121⟩] seg2122 valid2122

theorem f2123 : PackedForcing.Closed 16 s2123 :=
  checked [⟨s2122,f2122⟩] seg2123 valid2123

theorem f2124 : PackedForcing.Closed 16 s2124 :=
  checked [] seg2124 valid2124

theorem f2125 : PackedForcing.Closed 16 s2125 :=
  checked [⟨s2124,f2124⟩] seg2125 valid2125

theorem f2126 : PackedForcing.Closed 16 s2126 :=
  checked [⟨s2125,f2125⟩] seg2126 valid2126

theorem f2127 : PackedForcing.Closed 16 s2127 :=
  checked [] seg2127 valid2127

theorem f2128 : PackedForcing.Closed 16 s2128 :=
  checked [⟨s2127,f2127⟩] seg2128 valid2128

theorem f2129 : PackedForcing.Closed 16 s2129 :=
  checked [] seg2129 valid2129

theorem f2130 : PackedForcing.Closed 16 s2130 :=
  checked [⟨s2129,f2129⟩] seg2130 valid2130

theorem f2131 : PackedForcing.Closed 16 s2131 :=
  checked [⟨s2126,f2126⟩,⟨s2130,f2130⟩] seg2131 valid2131

theorem f2132 : PackedForcing.Closed 16 s2132 :=
  checked [⟨s2128,f2128⟩,⟨s2131,f2131⟩] seg2132 valid2132

theorem f2133 : PackedForcing.Closed 16 s2133 :=
  checked [⟨s2132,f2132⟩] seg2133 valid2133

theorem f2134 : PackedForcing.Closed 16 s2134 :=
  checked [⟨s2133,f2133⟩] seg2134 valid2134

theorem f2135 : PackedForcing.Closed 16 s2135 :=
  checked [] seg2135 valid2135

theorem f2136 : PackedForcing.Closed 16 s2136 :=
  checked [⟨s2135,f2135⟩] seg2136 valid2136

theorem f2137 : PackedForcing.Closed 16 s2137 :=
  checked [⟨s2126,f2126⟩,⟨s2136,f2136⟩] seg2137 valid2137

theorem f2138 : PackedForcing.Closed 16 s2138 :=
  checked [⟨s2137,f2137⟩] seg2138 valid2138

theorem f2139 : PackedForcing.Closed 16 s2139 :=
  checked [⟨s2138,f2138⟩] seg2139 valid2139

theorem f2140 : PackedForcing.Closed 16 s2140 :=
  checked [] seg2140 valid2140

theorem f2141 : PackedForcing.Closed 16 s2141 :=
  checked [⟨s2140,f2140⟩] seg2141 valid2141

theorem f2142 : PackedForcing.Closed 16 s2142 :=
  checked [⟨s2126,f2126⟩,⟨s2141,f2141⟩] seg2142 valid2142

theorem f2143 : PackedForcing.Closed 16 s2143 :=
  checked [⟨s2134,f2134⟩,⟨s2139,f2139⟩,⟨s2142,f2142⟩] seg2143 valid2143

theorem f2144 : PackedForcing.Closed 16 s2144 :=
  checked [⟨s2139,f2139⟩,⟨s2143,f2143⟩] seg2144 valid2144

theorem f2145 : PackedForcing.Closed 16 s2145 :=
  checked [⟨s2134,f2134⟩,⟨s2144,f2144⟩] seg2145 valid2145

theorem f2146 : PackedForcing.Closed 16 s2146 :=
  checked [⟨s2145,f2145⟩] seg2146 valid2146

theorem f2147 : PackedForcing.Closed 16 s2147 :=
  checked [⟨s2146,f2146⟩] seg2147 valid2147

theorem f2148 : PackedForcing.Closed 16 s2148 :=
  checked [] seg2148 valid2148

theorem f2149 : PackedForcing.Closed 16 s2149 :=
  checked [⟨s2148,f2148⟩] seg2149 valid2149

theorem f2150 : PackedForcing.Closed 16 s2150 :=
  checked [⟨s2126,f2126⟩,⟨s2149,f2149⟩] seg2150 valid2150

theorem f2151 : PackedForcing.Closed 16 s2151 :=
  checked [⟨s2150,f2150⟩] seg2151 valid2151

theorem f2152 : PackedForcing.Closed 16 s2152 :=
  checked [⟨s2151,f2151⟩] seg2152 valid2152

theorem f2153 : PackedForcing.Closed 16 s2153 :=
  checked [] seg2153 valid2153

theorem f2154 : PackedForcing.Closed 16 s2154 :=
  checked [⟨s2153,f2153⟩] seg2154 valid2154

theorem f2155 : PackedForcing.Closed 16 s2155 :=
  checked [⟨s2126,f2126⟩,⟨s2154,f2154⟩] seg2155 valid2155

theorem f2156 : PackedForcing.Closed 16 s2156 :=
  checked [⟨s2147,f2147⟩,⟨s2152,f2152⟩,⟨s2155,f2155⟩] seg2156 valid2156

theorem f2157 : PackedForcing.Closed 16 s2157 :=
  checked [⟨s2147,f2147⟩,⟨s2152,f2152⟩,⟨s2156,f2156⟩] seg2157 valid2157

theorem f2158 : PackedForcing.Closed 16 s2158 :=
  checked [⟨s2152,f2152⟩,⟨s2157,f2157⟩] seg2158 valid2158

theorem f2159 : PackedForcing.Closed 16 s2159 :=
  checked [⟨s2152,f2152⟩,⟨s2158,f2158⟩] seg2159 valid2159

theorem f2160 : PackedForcing.Closed 16 s2160 :=
  checked [⟨s2147,f2147⟩,⟨s2159,f2159⟩] seg2160 valid2160

theorem f2161 : PackedForcing.Closed 16 s2161 :=
  checked [⟨s2147,f2147⟩,⟨s2160,f2160⟩] seg2161 valid2161

theorem f2162 : PackedForcing.Closed 16 s2162 :=
  checked [⟨s2126,f2126⟩,⟨s2161,f2161⟩] seg2162 valid2162

theorem f2163 : PackedForcing.Closed 16 s2163 :=
  checked [⟨s2126,f2126⟩,⟨s2162,f2162⟩] seg2163 valid2163

theorem f2164 : PackedForcing.Closed 16 s2164 :=
  checked [⟨s2123,f2123⟩,⟨s2163,f2163⟩] seg2164 valid2164

theorem f2165 : PackedForcing.Closed 16 s2165 :=
  checked [⟨s2114,f2114⟩,⟨s2164,f2164⟩] seg2165 valid2165

theorem f2166 : PackedForcing.Closed 16 s2166 :=
  checked [] seg2166 valid2166

theorem f2167 : PackedForcing.Closed 16 s2167 :=
  checked [⟨s2166,f2166⟩] seg2167 valid2167

theorem f2168 : PackedForcing.Closed 16 s2168 :=
  checked [⟨s2167,f2167⟩] seg2168 valid2168

theorem f2169 : PackedForcing.Closed 16 s2169 :=
  checked [] seg2169 valid2169

theorem f2170 : PackedForcing.Closed 16 s2170 :=
  checked [⟨s2169,f2169⟩] seg2170 valid2170

theorem f2171 : PackedForcing.Closed 16 s2171 :=
  checked [⟨s2168,f2168⟩,⟨s2170,f2170⟩] seg2171 valid2171

theorem f2172 : PackedForcing.Closed 16 s2172 :=
  checked [⟨s2171,f2171⟩] seg2172 valid2172

theorem f2173 : PackedForcing.Closed 16 s2173 :=
  checked [⟨s2172,f2172⟩] seg2173 valid2173

theorem f2174 : PackedForcing.Closed 16 s2174 :=
  checked [] seg2174 valid2174

theorem f2175 : PackedForcing.Closed 16 s2175 :=
  checked [⟨s2174,f2174⟩] seg2175 valid2175

theorem f2176 : PackedForcing.Closed 16 s2176 :=
  checked [⟨s2175,f2175⟩] seg2176 valid2176

theorem f2177 : PackedForcing.Closed 16 s2177 :=
  checked [] seg2177 valid2177

theorem f2178 : PackedForcing.Closed 16 s2178 :=
  checked [⟨s2177,f2177⟩] seg2178 valid2178

theorem f2179 : PackedForcing.Closed 16 s2179 :=
  checked [⟨s2176,f2176⟩,⟨s2178,f2178⟩] seg2179 valid2179

theorem f2180 : PackedForcing.Closed 16 s2180 :=
  checked [⟨s2173,f2173⟩,⟨s2179,f2179⟩] seg2180 valid2180

theorem f2181 : PackedForcing.Closed 16 s2181 :=
  checked [⟨s2173,f2173⟩,⟨s2180,f2180⟩] seg2181 valid2181

theorem f2182 : PackedForcing.Closed 16 s2182 :=
  checked [⟨s2181,f2181⟩,⟨s1980,f1980⟩] seg2182 valid2182

theorem f2183 : PackedForcing.Closed 16 s2183 :=
  checked [] seg2183 valid2183

theorem f2184 : PackedForcing.Closed 16 s2184 :=
  checked [⟨s2183,f2183⟩] seg2184 valid2184

theorem f2185 : PackedForcing.Closed 16 s2185 :=
  checked [⟨s2184,f2184⟩] seg2185 valid2185

theorem f2186 : PackedForcing.Closed 16 s2186 :=
  checked [] seg2186 valid2186

theorem f2187 : PackedForcing.Closed 16 s2187 :=
  checked [⟨s2186,f2186⟩] seg2187 valid2187

theorem f2188 : PackedForcing.Closed 16 s2188 :=
  checked [⟨s2187,f2187⟩] seg2188 valid2188

theorem f2189 : PackedForcing.Closed 16 s2189 :=
  checked [] seg2189 valid2189

theorem f2190 : PackedForcing.Closed 16 s2190 :=
  checked [⟨s2189,f2189⟩] seg2190 valid2190

theorem f2191 : PackedForcing.Closed 16 s2191 :=
  checked [⟨s2188,f2188⟩,⟨s2190,f2190⟩] seg2191 valid2191

theorem f2192 : PackedForcing.Closed 16 s2192 :=
  checked [⟨s2191,f2191⟩] seg2192 valid2192

theorem f2193 : PackedForcing.Closed 16 s2193 :=
  checked [⟨s2192,f2192⟩] seg2193 valid2193

theorem f2194 : PackedForcing.Closed 16 s2194 :=
  checked [⟨s2193,f2193⟩] seg2194 valid2194

theorem f2195 : PackedForcing.Closed 16 s2195 :=
  checked [⟨s2194,f2194⟩] seg2195 valid2195

theorem f2196 : PackedForcing.Closed 16 s2196 :=
  checked [⟨s1625,f1625⟩] seg2196 valid2196

theorem f2197 : PackedForcing.Closed 16 s2197 :=
  checked [⟨s214,f214⟩,⟨s1625,f1625⟩,⟨s2196,f2196⟩,⟨s2195,f2195⟩] seg2197 valid2197

theorem f2198 : PackedForcing.Closed 16 s2198 :=
  checked [⟨s2185,f2185⟩,⟨s2195,f2195⟩,⟨s2197,f2197⟩] seg2198 valid2198

theorem f2199 : PackedForcing.Closed 16 s2199 :=
  checked [⟨s2198,f2198⟩] seg2199 valid2199

theorem f2200 : PackedForcing.Closed 16 s2200 :=
  checked [⟨s2199,f2199⟩] seg2200 valid2200

theorem f2201 : PackedForcing.Closed 16 s2201 :=
  checked [] seg2201 valid2201

theorem f2202 : PackedForcing.Closed 16 s2202 :=
  checked [] seg2202 valid2202

theorem f2203 : PackedForcing.Closed 16 s2203 :=
  checked [⟨s2201,f2201⟩,⟨s2202,f2202⟩] seg2203 valid2203

theorem f2204 : PackedForcing.Closed 16 s2204 :=
  checked [⟨s2203,f2203⟩] seg2204 valid2204

theorem f2205 : PackedForcing.Closed 16 s2205 :=
  checked [⟨s2204,f2204⟩] seg2205 valid2205

theorem f2206 : PackedForcing.Closed 16 s2206 :=
  checked [] seg2206 valid2206

theorem f2207 : PackedForcing.Closed 16 s2207 :=
  checked [] seg2207 valid2207

theorem f2208 : PackedForcing.Closed 16 s2208 :=
  checked [⟨s2206,f2206⟩,⟨s2207,f2207⟩] seg2208 valid2208

theorem f2209 : PackedForcing.Closed 16 s2209 :=
  checked [⟨s2165,f2165⟩,⟨s2205,f2205⟩,⟨s2208,f2208⟩] seg2209 valid2209

theorem f2210 : PackedForcing.Closed 16 s2210 :=
  checked [⟨s2209,f2209⟩] seg2210 valid2210

theorem f2211 : PackedForcing.Closed 16 s2211 :=
  checked [⟨s2200,f2200⟩,⟨s2210,f2210⟩] seg2211 valid2211

theorem f2212 : PackedForcing.Closed 16 s2212 :=
  checked [] seg2212 valid2212

theorem f2213 : PackedForcing.Closed 16 s2213 :=
  checked [⟨s2212,f2212⟩] seg2213 valid2213

theorem f2214 : PackedForcing.Closed 16 s2214 :=
  checked [⟨s2213,f2213⟩] seg2214 valid2214

theorem f2215 : PackedForcing.Closed 16 s2215 :=
  checked [] seg2215 valid2215

theorem f2216 : PackedForcing.Closed 16 s2216 :=
  checked [⟨s2215,f2215⟩] seg2216 valid2216

theorem f2217 : PackedForcing.Closed 16 s2217 :=
  checked [⟨s2216,f2216⟩] seg2217 valid2217

theorem f2218 : PackedForcing.Closed 16 s2218 :=
  checked [] seg2218 valid2218

theorem f2219 : PackedForcing.Closed 16 s2219 :=
  checked [⟨s2218,f2218⟩] seg2219 valid2219

theorem f2220 : PackedForcing.Closed 16 s2220 :=
  checked [⟨s2217,f2217⟩,⟨s2219,f2219⟩] seg2220 valid2220

theorem f2221 : PackedForcing.Closed 16 s2221 :=
  checked [⟨s2220,f2220⟩] seg2221 valid2221

theorem f2222 : PackedForcing.Closed 16 s2222 :=
  checked [⟨s2221,f2221⟩] seg2222 valid2222

theorem f2223 : PackedForcing.Closed 16 s2223 :=
  checked [⟨s2222,f2222⟩] seg2223 valid2223

theorem f2224 : PackedForcing.Closed 16 s2224 :=
  checked [⟨s2223,f2223⟩] seg2224 valid2224

theorem f2225 : PackedForcing.Closed 16 s2225 :=
  checked [⟨s2224,f2224⟩] seg2225 valid2225

theorem f2226 : PackedForcing.Closed 16 s2226 :=
  checked [⟨s2225,f2225⟩] seg2226 valid2226

theorem f2227 : PackedForcing.Closed 16 s2227 :=
  checked [⟨s2226,f2226⟩] seg2227 valid2227

theorem f2228 : PackedForcing.Closed 16 s2228 :=
  checked [] seg2228 valid2228

theorem f2229 : PackedForcing.Closed 16 s2229 :=
  checked [] seg2229 valid2229

theorem f2230 : PackedForcing.Closed 16 s2230 :=
  checked [⟨s1127,f1127⟩,⟨s2228,f2228⟩,⟨s2229,f2229⟩,⟨s2227,f2227⟩] seg2230 valid2230

theorem f2231 : PackedForcing.Closed 16 s2231 :=
  checked [⟨s2214,f2214⟩,⟨s2227,f2227⟩,⟨s2230,f2230⟩] seg2231 valid2231

theorem f2232 : PackedForcing.Closed 16 s2232 :=
  checked [⟨s2211,f2211⟩,⟨s2231,f2231⟩] seg2232 valid2232

theorem f2233 : PackedForcing.Closed 16 s2233 :=
  checked [] seg2233 valid2233

theorem f2234 : PackedForcing.Closed 16 s2234 :=
  checked [⟨s2233,f2233⟩] seg2234 valid2234

theorem f2235 : PackedForcing.Closed 16 s2235 :=
  checked [⟨s2234,f2234⟩] seg2235 valid2235

theorem f2236 : PackedForcing.Closed 16 s2236 :=
  checked [] seg2236 valid2236

theorem f2237 : PackedForcing.Closed 16 s2237 :=
  checked [⟨s2236,f2236⟩] seg2237 valid2237

theorem f2238 : PackedForcing.Closed 16 s2238 :=
  checked [⟨s2235,f2235⟩,⟨s2237,f2237⟩] seg2238 valid2238

theorem f2239 : PackedForcing.Closed 16 s2239 :=
  checked [⟨s2238,f2238⟩] seg2239 valid2239

theorem f2240 : PackedForcing.Closed 16 s2240 :=
  checked [⟨s2239,f2239⟩] seg2240 valid2240

theorem f2241 : PackedForcing.Closed 16 s2241 :=
  checked [] seg2241 valid2241

theorem f2242 : PackedForcing.Closed 16 s2242 :=
  checked [⟨s2241,f2241⟩] seg2242 valid2242

theorem f2243 : PackedForcing.Closed 16 s2243 :=
  checked [⟨s2242,f2242⟩] seg2243 valid2243

theorem f2244 : PackedForcing.Closed 16 s2244 :=
  checked [⟨s2243,f2243⟩] seg2244 valid2244

theorem f2245 : PackedForcing.Closed 16 s2245 :=
  checked [] seg2245 valid2245

theorem f2246 : PackedForcing.Closed 16 s2246 :=
  checked [⟨s2245,f2245⟩] seg2246 valid2246

theorem f2247 : PackedForcing.Closed 16 s2247 :=
  checked [⟨s2244,f2244⟩,⟨s2246,f2246⟩] seg2247 valid2247

theorem f2248 : PackedForcing.Closed 16 s2248 :=
  checked [⟨s2240,f2240⟩,⟨s2244,f2244⟩,⟨s2247,f2247⟩] seg2248 valid2248

theorem f2249 : PackedForcing.Closed 16 s2249 :=
  checked [⟨s2244,f2244⟩,⟨s2248,f2248⟩] seg2249 valid2249

theorem f2250 : PackedForcing.Closed 16 s2250 :=
  checked [⟨s2240,f2240⟩,⟨s2249,f2249⟩] seg2250 valid2250

theorem f2251 : PackedForcing.Closed 16 s2251 :=
  checked [⟨s2250,f2250⟩] seg2251 valid2251

theorem f2252 : PackedForcing.Closed 16 s2252 :=
  checked [] seg2252 valid2252

theorem f2253 : PackedForcing.Closed 16 s2253 :=
  checked [⟨s2252,f2252⟩] seg2253 valid2253

theorem f2254 : PackedForcing.Closed 16 s2254 :=
  checked [⟨s2253,f2253⟩] seg2254 valid2254

theorem f2255 : PackedForcing.Closed 16 s2255 :=
  checked [] seg2255 valid2255

theorem f2256 : PackedForcing.Closed 16 s2256 :=
  checked [⟨s2255,f2255⟩] seg2256 valid2256

theorem f2257 : PackedForcing.Closed 16 s2257 :=
  checked [⟨s2254,f2254⟩,⟨s2256,f2256⟩] seg2257 valid2257

theorem f2258 : PackedForcing.Closed 16 s2258 :=
  checked [⟨s2251,f2251⟩,⟨s2257,f2257⟩] seg2258 valid2258

theorem f2259 : PackedForcing.Closed 16 s2259 :=
  checked [⟨s2258,f2258⟩] seg2259 valid2259

theorem f2260 : PackedForcing.Closed 16 s2260 :=
  checked [⟨s2259,f2259⟩] seg2260 valid2260

theorem f2261 : PackedForcing.Closed 16 s2261 :=
  checked [⟨s2260,f2260⟩] seg2261 valid2261

theorem f2262 : PackedForcing.Closed 16 s2262 :=
  checked [⟨s2261,f2261⟩] seg2262 valid2262

theorem f2263 : PackedForcing.Closed 16 s2263 :=
  checked [⟨s2262,f2262⟩] seg2263 valid2263

theorem f2264 : PackedForcing.Closed 16 s2264 :=
  checked [] seg2264 valid2264

theorem f2265 : PackedForcing.Closed 16 s2265 :=
  checked [] seg2265 valid2265

theorem f2266 : PackedForcing.Closed 16 s2266 :=
  checked [⟨s2265,f2265⟩] seg2266 valid2266

theorem f2267 : PackedForcing.Closed 16 s2267 :=
  checked [⟨s2266,f2266⟩] seg2267 valid2267

theorem f2268 : PackedForcing.Closed 16 s2268 :=
  checked [] seg2268 valid2268

theorem f2269 : PackedForcing.Closed 16 s2269 :=
  checked [⟨s2268,f2268⟩] seg2269 valid2269

theorem f2270 : PackedForcing.Closed 16 s2270 :=
  checked [⟨s2267,f2267⟩,⟨s2269,f2269⟩] seg2270 valid2270

theorem f2271 : PackedForcing.Closed 16 s2271 :=
  checked [⟨s2270,f2270⟩] seg2271 valid2271

theorem f2272 : PackedForcing.Closed 16 s2272 :=
  checked [] seg2272 valid2272

theorem f2273 : PackedForcing.Closed 16 s2273 :=
  checked [⟨s2272,f2272⟩] seg2273 valid2273

theorem f2274 : PackedForcing.Closed 16 s2274 :=
  checked [⟨s2273,f2273⟩] seg2274 valid2274

theorem f2275 : PackedForcing.Closed 16 s2275 :=
  checked [⟨s2274,f2274⟩] seg2275 valid2275

theorem f2276 : PackedForcing.Closed 16 s2276 :=
  checked [] seg2276 valid2276

theorem f2277 : PackedForcing.Closed 16 s2277 :=
  checked [⟨s2276,f2276⟩] seg2277 valid2277

theorem f2278 : PackedForcing.Closed 16 s2278 :=
  checked [⟨s2275,f2275⟩,⟨s2277,f2277⟩] seg2278 valid2278

theorem f2279 : PackedForcing.Closed 16 s2279 :=
  checked [⟨s2278,f2278⟩] seg2279 valid2279

theorem f2280 : PackedForcing.Closed 16 s2280 :=
  checked [⟨s2279,f2279⟩] seg2280 valid2280

theorem f2281 : PackedForcing.Closed 16 s2281 :=
  checked [] seg2281 valid2281

theorem f2282 : PackedForcing.Closed 16 s2282 :=
  checked [⟨s2281,f2281⟩] seg2282 valid2282

theorem f2283 : PackedForcing.Closed 16 s2283 :=
  checked [⟨s2282,f2282⟩] seg2283 valid2283

theorem f2284 : PackedForcing.Closed 16 s2284 :=
  checked [⟨s2283,f2283⟩] seg2284 valid2284

theorem f2285 : PackedForcing.Closed 16 s2285 :=
  checked [] seg2285 valid2285

theorem f2286 : PackedForcing.Closed 16 s2286 :=
  checked [⟨s2285,f2285⟩] seg2286 valid2286

theorem f2287 : PackedForcing.Closed 16 s2287 :=
  checked [⟨s2284,f2284⟩,⟨s2286,f2286⟩] seg2287 valid2287

theorem f2288 : PackedForcing.Closed 16 s2288 :=
  checked [⟨s2280,f2280⟩,⟨s2287,f2287⟩] seg2288 valid2288

theorem f2289 : PackedForcing.Closed 16 s2289 :=
  checked [⟨s2288,f2288⟩] seg2289 valid2289

theorem f2290 : PackedForcing.Closed 16 s2290 :=
  checked [⟨s2289,f2289⟩] seg2290 valid2290

theorem f2291 : PackedForcing.Closed 16 s2291 :=
  checked [] seg2291 valid2291

theorem f2292 : PackedForcing.Closed 16 s2292 :=
  checked [⟨s2291,f2291⟩] seg2292 valid2292

theorem f2293 : PackedForcing.Closed 16 s2293 :=
  checked [⟨s2292,f2292⟩] seg2293 valid2293

theorem f2294 : PackedForcing.Closed 16 s2294 :=
  checked [⟨s2293,f2293⟩] seg2294 valid2294

theorem f2295 : PackedForcing.Closed 16 s2295 :=
  checked [] seg2295 valid2295

theorem f2296 : PackedForcing.Closed 16 s2296 :=
  checked [⟨s2295,f2295⟩] seg2296 valid2296

theorem f2297 : PackedForcing.Closed 16 s2297 :=
  checked [⟨s2294,f2294⟩,⟨s2296,f2296⟩] seg2297 valid2297

theorem f2298 : PackedForcing.Closed 16 s2298 :=
  checked [⟨s2290,f2290⟩,⟨s2294,f2294⟩,⟨s2297,f2297⟩] seg2298 valid2298

theorem f2299 : PackedForcing.Closed 16 s2299 :=
  checked [⟨s2294,f2294⟩,⟨s2298,f2298⟩] seg2299 valid2299

theorem f2300 : PackedForcing.Closed 16 s2300 :=
  checked [⟨s2294,f2294⟩,⟨s2299,f2299⟩] seg2300 valid2300

theorem f2301 : PackedForcing.Closed 16 s2301 :=
  checked [⟨s2290,f2290⟩,⟨s2300,f2300⟩] seg2301 valid2301

theorem f2302 : PackedForcing.Closed 16 s2302 :=
  checked [⟨s2290,f2290⟩,⟨s2301,f2301⟩] seg2302 valid2302

theorem f2303 : PackedForcing.Closed 16 s2303 :=
  checked [⟨s2302,f2302⟩] seg2303 valid2303

theorem f2304 : PackedForcing.Closed 16 s2304 :=
  checked [⟨s2271,f2271⟩,⟨s2303,f2303⟩] seg2304 valid2304

theorem f2305 : PackedForcing.Closed 16 s2305 :=
  checked [⟨s2264,f2264⟩,⟨s2304,f2304⟩] seg2305 valid2305

theorem f2306 : PackedForcing.Closed 16 s2306 :=
  checked [⟨s2305,f2305⟩] seg2306 valid2306

theorem f2307 : PackedForcing.Closed 16 s2307 :=
  checked [⟨s2306,f2306⟩] seg2307 valid2307

theorem f2308 : PackedForcing.Closed 16 s2308 :=
  checked [] seg2308 valid2308

theorem f2309 : PackedForcing.Closed 16 s2309 :=
  checked [] seg2309 valid2309

theorem f2310 : PackedForcing.Closed 16 s2310 :=
  checked [⟨s2309,f2309⟩] seg2310 valid2310

theorem f2311 : PackedForcing.Closed 16 s2311 :=
  checked [⟨s2310,f2310⟩] seg2311 valid2311

theorem f2312 : PackedForcing.Closed 16 s2312 :=
  checked [] seg2312 valid2312

theorem f2313 : PackedForcing.Closed 16 s2313 :=
  checked [⟨s2312,f2312⟩] seg2313 valid2313

theorem f2314 : PackedForcing.Closed 16 s2314 :=
  checked [⟨s2311,f2311⟩,⟨s2313,f2313⟩] seg2314 valid2314

theorem f2315 : PackedForcing.Closed 16 s2315 :=
  checked [⟨s2314,f2314⟩] seg2315 valid2315

theorem f2316 : PackedForcing.Closed 16 s2316 :=
  checked [] seg2316 valid2316

theorem f2317 : PackedForcing.Closed 16 s2317 :=
  checked [⟨s2316,f2316⟩] seg2317 valid2317

theorem f2318 : PackedForcing.Closed 16 s2318 :=
  checked [⟨s2317,f2317⟩] seg2318 valid2318

theorem f2319 : PackedForcing.Closed 16 s2319 :=
  checked [] seg2319 valid2319

theorem f2320 : PackedForcing.Closed 16 s2320 :=
  checked [⟨s2319,f2319⟩] seg2320 valid2320

theorem f2321 : PackedForcing.Closed 16 s2321 :=
  checked [⟨s2318,f2318⟩,⟨s2320,f2320⟩] seg2321 valid2321

theorem f2322 : PackedForcing.Closed 16 s2322 :=
  checked [⟨s2321,f2321⟩] seg2322 valid2322

theorem f2323 : PackedForcing.Closed 16 s2323 :=
  checked [⟨s2315,f2315⟩,⟨s2322,f2322⟩] seg2323 valid2323

theorem f2324 : PackedForcing.Closed 16 s2324 :=
  checked [⟨s2308,f2308⟩,⟨s2323,f2323⟩] seg2324 valid2324

theorem f2325 : PackedForcing.Closed 16 s2325 :=
  checked [⟨s2324,f2324⟩] seg2325 valid2325

theorem f2326 : PackedForcing.Closed 16 s2326 :=
  checked [⟨s2325,f2325⟩] seg2326 valid2326

theorem f2327 : PackedForcing.Closed 16 s2327 :=
  checked [] seg2327 valid2327

theorem f2328 : PackedForcing.Closed 16 s2328 :=
  checked [⟨s2327,f2327⟩] seg2328 valid2328

theorem f2329 : PackedForcing.Closed 16 s2329 :=
  checked [⟨s2328,f2328⟩] seg2329 valid2329

theorem f2330 : PackedForcing.Closed 16 s2330 :=
  checked [⟨s2326,f2326⟩,⟨s2329,f2329⟩] seg2330 valid2330

theorem f2331 : PackedForcing.Closed 16 s2331 :=
  checked [] seg2331 valid2331

theorem f2332 : PackedForcing.Closed 16 s2332 :=
  checked [] seg2332 valid2332

theorem f2333 : PackedForcing.Closed 16 s2333 :=
  checked [⟨s2332,f2332⟩] seg2333 valid2333

theorem f2334 : PackedForcing.Closed 16 s2334 :=
  checked [⟨s2333,f2333⟩] seg2334 valid2334

theorem f2335 : PackedForcing.Closed 16 s2335 :=
  checked [] seg2335 valid2335

theorem f2336 : PackedForcing.Closed 16 s2336 :=
  checked [⟨s2335,f2335⟩] seg2336 valid2336

theorem f2337 : PackedForcing.Closed 16 s2337 :=
  checked [⟨s2334,f2334⟩,⟨s2336,f2336⟩] seg2337 valid2337

theorem f2338 : PackedForcing.Closed 16 s2338 :=
  checked [⟨s2337,f2337⟩] seg2338 valid2338

theorem f2339 : PackedForcing.Closed 16 s2339 :=
  checked [] seg2339 valid2339

theorem f2340 : PackedForcing.Closed 16 s2340 :=
  checked [⟨s2339,f2339⟩] seg2340 valid2340

theorem f2341 : PackedForcing.Closed 16 s2341 :=
  checked [⟨s2340,f2340⟩] seg2341 valid2341

theorem f2342 : PackedForcing.Closed 16 s2342 :=
  checked [] seg2342 valid2342

theorem f2343 : PackedForcing.Closed 16 s2343 :=
  checked [⟨s2342,f2342⟩] seg2343 valid2343

theorem f2344 : PackedForcing.Closed 16 s2344 :=
  checked [⟨s2341,f2341⟩,⟨s2343,f2343⟩] seg2344 valid2344

theorem f2345 : PackedForcing.Closed 16 s2345 :=
  checked [⟨s2344,f2344⟩] seg2345 valid2345

theorem f2346 : PackedForcing.Closed 16 s2346 :=
  checked [⟨s2338,f2338⟩,⟨s2345,f2345⟩] seg2346 valid2346

theorem f2347 : PackedForcing.Closed 16 s2347 :=
  checked [⟨s2331,f2331⟩,⟨s2346,f2346⟩] seg2347 valid2347

theorem f2348 : PackedForcing.Closed 16 s2348 :=
  checked [⟨s2347,f2347⟩] seg2348 valid2348

theorem f2349 : PackedForcing.Closed 16 s2349 :=
  checked [] seg2349 valid2349

theorem f2350 : PackedForcing.Closed 16 s2350 :=
  checked [⟨s2349,f2349⟩] seg2350 valid2350

theorem f2351 : PackedForcing.Closed 16 s2351 :=
  checked [⟨s2350,f2350⟩] seg2351 valid2351

theorem f2352 : PackedForcing.Closed 16 s2352 :=
  checked [] seg2352 valid2352

theorem f2353 : PackedForcing.Closed 16 s2353 :=
  checked [⟨s2352,f2352⟩] seg2353 valid2353

theorem f2354 : PackedForcing.Closed 16 s2354 :=
  checked [⟨s2351,f2351⟩,⟨s2353,f2353⟩] seg2354 valid2354

theorem f2355 : PackedForcing.Closed 16 s2355 :=
  checked [⟨s2354,f2354⟩] seg2355 valid2355

theorem f2356 : PackedForcing.Closed 16 s2356 :=
  checked [⟨s2347,f2347⟩] seg2356 valid2356

theorem f2357 : PackedForcing.Closed 16 s2357 :=
  checked [⟨s2356,f2356⟩] seg2357 valid2357

theorem f2358 : PackedForcing.Closed 16 s2358 :=
  checked [⟨s2347,f2347⟩] seg2358 valid2358

theorem f2359 : PackedForcing.Closed 16 s2359 :=
  checked [⟨s2357,f2357⟩,⟨s2358,f2358⟩] seg2359 valid2359

theorem f2360 : PackedForcing.Closed 16 s2360 :=
  checked [⟨s2359,f2359⟩] seg2360 valid2360

theorem f2361 : PackedForcing.Closed 16 s2361 :=
  checked [⟨s2355,f2355⟩,⟨s2360,f2360⟩] seg2361 valid2361

theorem f2362 : PackedForcing.Closed 16 s2362 :=
  checked [⟨s2348,f2348⟩,⟨s2361,f2361⟩] seg2362 valid2362

theorem f2363 : PackedForcing.Closed 16 s2363 :=
  checked [⟨s2326,f2326⟩,⟨s2347,f2347⟩,⟨s2330,f2330⟩,⟨s2362,f2362⟩] seg2363 valid2363

theorem f2364 : PackedForcing.Closed 16 s2364 :=
  checked [⟨s2326,f2326⟩,⟨s2330,f2330⟩,⟨s2347,f2347⟩,⟨s2363,f2363⟩] seg2364 valid2364

theorem f2365 : PackedForcing.Closed 16 s2365 :=
  checked [⟨s2326,f2326⟩,⟨s2330,f2330⟩,⟨s2364,f2364⟩] seg2365 valid2365

theorem f2366 : PackedForcing.Closed 16 s2366 :=
  checked [⟨s2307,f2307⟩,⟨s2326,f2326⟩,⟨s2365,f2365⟩] seg2366 valid2366

theorem f2367 : PackedForcing.Closed 16 s2367 :=
  checked [⟨s2326,f2326⟩,⟨s2366,f2366⟩] seg2367 valid2367

theorem f2368 : PackedForcing.Closed 16 s2368 :=
  checked [⟨s2307,f2307⟩,⟨s2367,f2367⟩] seg2368 valid2368

theorem f2369 : PackedForcing.Closed 16 s2369 :=
  checked [⟨s2368,f2368⟩] seg2369 valid2369

theorem f2370 : PackedForcing.Closed 16 s2370 :=
  checked [⟨s2369,f2369⟩] seg2370 valid2370

theorem f2371 : PackedForcing.Closed 16 s2371 :=
  checked [⟨s2370,f2370⟩] seg2371 valid2371

theorem f2372 : PackedForcing.Closed 16 s2372 :=
  checked [⟨s2371,f2371⟩] seg2372 valid2372

theorem f2373 : PackedForcing.Closed 16 s2373 :=
  checked [⟨s2372,f2372⟩] seg2373 valid2373

theorem f2374 : PackedForcing.Closed 16 s2374 :=
  checked [⟨s2263,f2263⟩,⟨s2373,f2373⟩] seg2374 valid2374

theorem f2375 : PackedForcing.Closed 16 s2375 :=
  checked [] seg2375 valid2375

theorem f2376 : PackedForcing.Closed 16 s2376 :=
  checked [⟨s2375,f2375⟩] seg2376 valid2376

theorem f2377 : PackedForcing.Closed 16 s2377 :=
  checked [⟨s2376,f2376⟩] seg2377 valid2377

theorem f2378 : PackedForcing.Closed 16 s2378 :=
  checked [] seg2378 valid2378

theorem f2379 : PackedForcing.Closed 16 s2379 :=
  checked [⟨s2378,f2378⟩] seg2379 valid2379

theorem f2380 : PackedForcing.Closed 16 s2380 :=
  checked [⟨s2377,f2377⟩,⟨s2379,f2379⟩] seg2380 valid2380

theorem f2381 : PackedForcing.Closed 16 s2381 :=
  checked [⟨s2380,f2380⟩] seg2381 valid2381

theorem f2382 : PackedForcing.Closed 16 s2382 :=
  checked [⟨s2381,f2381⟩] seg2382 valid2382

theorem f2383 : PackedForcing.Closed 16 s2383 :=
  checked [] seg2383 valid2383

theorem f2384 : PackedForcing.Closed 16 s2384 :=
  checked [⟨s2383,f2383⟩] seg2384 valid2384

theorem f2385 : PackedForcing.Closed 16 s2385 :=
  checked [⟨s2384,f2384⟩] seg2385 valid2385

theorem f2386 : PackedForcing.Closed 16 s2386 :=
  checked [] seg2386 valid2386

end ErdosGyarfas.Rows.K16
