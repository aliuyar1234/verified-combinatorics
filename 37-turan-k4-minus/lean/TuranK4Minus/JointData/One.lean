namespace TuranK4Minus.JointData.One
private def scoreWordRow0 : Nat := 0x0
private def scoreWordRow1 : Nat := 0x0
private def scoreWordPart0_2 (i : Nat) := if i < 1 then scoreWordRow0 else scoreWordRow1
private def scoreWord (i : Nat) := scoreWordPart0_2 i
def score (i : Nat) := ((scoreWord (i/10)) >>> (192*(i%10))) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffff
end TuranK4Minus.JointData.One
