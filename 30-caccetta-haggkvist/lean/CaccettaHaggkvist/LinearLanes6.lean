import CaccettaHaggkvist.LinearLanes6_0
import CaccettaHaggkvist.LinearLanes6_8
import CaccettaHaggkvist.LinearLanes6_16
import CaccettaHaggkvist.LinearLanes6_24
import CaccettaHaggkvist.LinearLanes6_32
import CaccettaHaggkvist.LinearLanes6_40
import CaccettaHaggkvist.LinearLanes6_48
import CaccettaHaggkvist.LinearLanes6_56
import CaccettaHaggkvist.LinearLanes6_64
import CaccettaHaggkvist.LinearLanes6_72
import CaccettaHaggkvist.LinearLanes6_80
import CaccettaHaggkvist.LinearLanes6_88
import CaccettaHaggkvist.LinearLanes6_96
import CaccettaHaggkvist.LinearLanes6_104
import CaccettaHaggkvist.LinearLanes6_112
import CaccettaHaggkvist.LinearLanes6_120
import CaccettaHaggkvist.LinearLanes6_128
import CaccettaHaggkvist.LinearLanes6_136
import CaccettaHaggkvist.LinearLanes6_144
import CaccettaHaggkvist.LinearLanes6_152
import CaccettaHaggkvist.LinearLanes6_160
import CaccettaHaggkvist.LinearLanes6_168
import CaccettaHaggkvist.LinearLanes6_176
import CaccettaHaggkvist.LinearLanes6_184
import CaccettaHaggkvist.LinearLanes6_192
import CaccettaHaggkvist.LinearLanes6_200
import CaccettaHaggkvist.LinearLanes6_208
import CaccettaHaggkvist.LinearLanes6_216
import CaccettaHaggkvist.LinearLanes6_224
import CaccettaHaggkvist.LinearLanes6_232
import CaccettaHaggkvist.LinearLanes6_240
import CaccettaHaggkvist.LinearLanes6_248
import CaccettaHaggkvist.LinearLanes6_256
import CaccettaHaggkvist.LinearLanes6_264
import CaccettaHaggkvist.LinearLanes6_272
import CaccettaHaggkvist.LinearLanes6_280
import CaccettaHaggkvist.LinearLanes6_288
import CaccettaHaggkvist.LinearLanes6_296
import CaccettaHaggkvist.LinearLanes6_304
import CaccettaHaggkvist.LinearLanes6_312

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def linearCache (i e : Nat) : Int :=
  let v := (if i < 160 then (if i < 80 then (if i < 40 then (if i < 16 then (if i < 8 then linearPack0 ((i-0)*243+e) else linearPack8 ((i-8)*243+e)) else (if i < 24 then linearPack16 ((i-16)*243+e) else (if i < 32 then linearPack24 ((i-24)*243+e) else linearPack32 ((i-32)*243+e)))) else (if i < 56 then (if i < 48 then linearPack40 ((i-40)*243+e) else linearPack48 ((i-48)*243+e)) else (if i < 64 then linearPack56 ((i-56)*243+e) else (if i < 72 then linearPack64 ((i-64)*243+e) else linearPack72 ((i-72)*243+e))))) else (if i < 120 then (if i < 96 then (if i < 88 then linearPack80 ((i-80)*243+e) else linearPack88 ((i-88)*243+e)) else (if i < 104 then linearPack96 ((i-96)*243+e) else (if i < 112 then linearPack104 ((i-104)*243+e) else linearPack112 ((i-112)*243+e)))) else (if i < 136 then (if i < 128 then linearPack120 ((i-120)*243+e) else linearPack128 ((i-128)*243+e)) else (if i < 144 then linearPack136 ((i-136)*243+e) else (if i < 152 then linearPack144 ((i-144)*243+e) else linearPack152 ((i-152)*243+e)))))) else (if i < 240 then (if i < 200 then (if i < 176 then (if i < 168 then linearPack160 ((i-160)*243+e) else linearPack168 ((i-168)*243+e)) else (if i < 184 then linearPack176 ((i-176)*243+e) else (if i < 192 then linearPack184 ((i-184)*243+e) else linearPack192 ((i-192)*243+e)))) else (if i < 216 then (if i < 208 then linearPack200 ((i-200)*243+e) else linearPack208 ((i-208)*243+e)) else (if i < 224 then linearPack216 ((i-216)*243+e) else (if i < 232 then linearPack224 ((i-224)*243+e) else linearPack232 ((i-232)*243+e))))) else (if i < 280 then (if i < 256 then (if i < 248 then linearPack240 ((i-240)*243+e) else linearPack248 ((i-248)*243+e)) else (if i < 264 then linearPack256 ((i-256)*243+e) else (if i < 272 then linearPack264 ((i-264)*243+e) else linearPack272 ((i-272)*243+e)))) else (if i < 296 then (if i < 288 then linearPack280 ((i-280)*243+e) else linearPack288 ((i-288)*243+e)) else (if i < 304 then linearPack296 ((i-296)*243+e) else (if i < 312 then linearPack304 ((i-304)*243+e) else linearPack312 ((i-312)*243+e)))))))
  if v%2=0 then (v/2 : Nat) else -((v/2 : Nat) : Int)-1

end CaccettaHaggkvist.Canon6
