import CaccettaHaggkvist.ProductStem6
import CaccettaHaggkvist.ProductPattern6

namespace CaccettaHaggkvist.Canon6
open FlagCertificate
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
/-- The contribution of the first five base-three digits to the four packed fields. -/
private def loNumber (l : List E) := 11135613625345*trit (prodEdge l 0)+33406838637571*trit (prodEdge l 1)+100193001284617*trit (prodEdge l 2)+137552282651*trit (prodEdge l 3)+300606510074961*trit (prodEdge l 4)
private theorem loChecked : everyNat 243 (fun a => decide (prodStemLo a = loNumber (unpack 5 a)))=true := by decide +kernel
/-- The contribution of the last five digits, including their positional weights. -/
private def hiNumber (l : List E) := 901736986340352*trit (prodEdge l 0)+412656847872*trit (prodEdge l 1)+2705210958938112*trit (prodEdge l 2)+1237969797120*trit (prodEdge l 3)+3710851743987*trit (prodEdge l 4)
private theorem hiChecked : everyNat 243 (fun a => decide (prodStemHi a = hiNumber (unpack 5 a)))=true := by decide +kernel
private theorem splitFields (a b c d : Nat) (ha:a<1024) (hb:b<4096) (hc:c<32768) (hd:d<65536) :
  let z := a+1024*(b+4096*(c+32768*d))
  prodField1 z=a ∧ prodField2 z=b ∧ prodField3 z=c ∧ prodField4 z=d := by
  dsimp only
  simp only [prodField1,prodField2,prodField3,prodField4,Nat.shiftRight_eq_div_pow]
  rw [show (2:Nat)^10=1024 by decide,show (2:Nat)^22=4194304 by decide,show (2:Nat)^37=137438953472 by decide]
  omega

/-- Each half has 243 possible inputs. Linearity combines their checked values,
so extracting a field requires only its digit bound and the two half-table identities. -/
theorem stemOnWords (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : E) :
  let u := [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]
  let z := productStem (pack u)
  prodField1 z=productType1 u*729+productPrefix1 u ∧
  prodField2 z=productType2 u*729+productPrefix2 u ∧
  prodField3 z=productType3 u*729+productPrefix3 u ∧
  prodField4 z=productType4 u*81+productPrefix4 u := by
  let u : List E := [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]
  let lo : List E := [x0,x1,x2,x3,x4]
  let hi : List E := [x5,x6,x7,x8,x9]
  change prodField1 (productStem (pack u))=productType1 u*729+productPrefix1 u ∧ prodField2 (productStem (pack u))=productType2 u*729+productPrefix2 u ∧ prodField3 (productStem (pack u))=productType3 u*729+productPrefix3 u ∧ prodField4 (productStem (pack u))=productType4 u*81+productPrefix4 u
  have ev : pack u=pack lo+243*pack hi := by
    change (trit x0+3*(trit x1+3*(trit x2+3*(trit x3+3*(trit x4+3*(trit x5+3*(trit x6+3*(trit x7+3*(trit x8+3*(trit x9+3*0))))))))))=(trit x0+3*(trit x1+3*(trit x2+3*(trit x3+3*(trit x4+3*0)))))+243*(trit x5+3*(trit x6+3*(trit x7+3*(trit x8+3*(trit x9+3*0)))))
    omega
  have lob : pack lo<243 := by
    rw [← (show (3:Nat)^5=243 by decide)]
    exact pack_lt lo
  have lov := of_decide_eq_true (everyNat_spec loChecked (pack lo) lob)
  rw [show unpack 5 (pack lo)=lo from unpack_pack lo] at lov
  have hib : pack hi<243 := by
    rw [← (show (3:Nat)^5=243 by decide)]
    exact pack_lt hi
  have hiv := of_decide_eq_true (everyNat_spec hiChecked (pack hi) hib)
  rw [show unpack 5 (pack hi)=hi from unpack_pack hi] at hiv
  have rep : productStem (pack u) = (productType1 u*729+productPrefix1 u)+1024*((productType2 u*729+productPrefix2 u)+4096*((productType3 u*729+productPrefix3 u)+32768*(productType4 u*81+productPrefix4 u))) := by
    rw [productStem,ev,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lob,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lob,Nat.zero_add,lov,hiv]
    change (11135613625345*trit x0+33406838637571*trit x1+100193001284617*trit x2+137552282651*trit x3+300606510074961*trit x4)+(901736986340352*trit x5+412656847872*trit x6+2705210958938112*trit x7+1237969797120*trit x8+3710851743987*trit x9)=(0*729+(trit x0+3*(trit x1+3*(trit x2+3*(trit x3+3*(trit x4+3*(trit x9+3*0)))))))+1024*(((trit x0+3*0)*729+(trit x1+3*(trit x4+3*(trit x2+3*(trit x5+3*(trit x3+3*(trit x6+3*0)))))))+4096*(((trit x0+3*(trit x1+3*(trit x4+3*0)))*729+(trit x2+3*(trit x5+3*(trit x7+3*(trit x3+3*(trit x6+3*(trit x8+3*0)))))))+32768*((trit x0+3*(trit x1+3*(trit x2+3*(trit x4+3*(trit x5+3*(trit x7+3*0))))))*81+(trit x3+3*(trit x6+3*(trit x8+3*(trit x9+3*0)))))))
    omega
  rw [rep]
  apply splitFields
  · have h0 : productType1 u < 1 := by
      rw [← (show (3:Nat)^0=1 by decide)]
      exact pack_lt []
    have h1 : productPrefix1 u < 729 := by
      rw [← (show (3:Nat)^6=729 by decide)]
      exact pack_lt [x0,x1,x2,x3,x4,x9]
    omega
  · have h0 : productType2 u < 3 := by
      rw [← (show (3:Nat)^1=3 by decide)]
      exact pack_lt [x0]
    have h1 : productPrefix2 u < 729 := by
      rw [← (show (3:Nat)^6=729 by decide)]
      exact pack_lt [x1,x4,x2,x5,x3,x6]
    omega
  · have h0 : productType3 u < 27 := by
      rw [← (show (3:Nat)^3=27 by decide)]
      exact pack_lt [x0,x1,x4]
    have h1 : productPrefix3 u < 729 := by
      rw [← (show (3:Nat)^6=729 by decide)]
      exact pack_lt [x2,x5,x7,x3,x6,x8]
    omega
  · have h0 : productType4 u < 729 := by
      rw [← (show (3:Nat)^6=729 by decide)]
      exact pack_lt [x0,x1,x2,x4,x5,x7]
    have h1 : productPrefix4 u < 81 := by
      rw [← (show (3:Nat)^4=81 by decide)]
      exact pack_lt [x3,x6,x8,x9]
    omega
end CaccettaHaggkvist.Canon6
