import TuranK4Minus.GramCache
namespace TuranK4Minus.GramCache.B0
set_option maxHeartbeats 0
set_option maxRecDepth 4000
private def col0 : Int := 0x2bce03c6a1ffffffffffffffffffffffffffe577f2c732ffffffffffffffffffffffffffb214485ce1ffffffffffffffffffffffffffe9159b7eb4ffffffffffffffffffffffffffdad100eadc
private def col1 : Int := -0x75c10f53ffffffffffffffffffffffffff73f95ce5b200000000000000000000000001511f966638fffffffffffffffffffffffffdd56b2a9d06000000000000000000000000022c3173e5a9
private def col2 : Int := -0x48c7f795000000000000000000000000000097c41f22ffffffffffffffffffffffffff69638e511600000000000000000000000000e821b22cd7ffffffffffffffffffffffffff1b8defebee
private def col3 : Int := -0x63ece842ffffffffffffffffffffffffffffb0a7043800000000000000000000000000007ebf9b78ffffffffffffffffffffffffff02425140f200000000000000000000000000fd2e77be2a
private def col4 : Int := -0x42559c7a0000000000000000000000000000024ba7ef0000000000000000000000000000001b57b7000000000000000000000000000030ca4502ffffffffffffffffffffffffffff25139194
private def colValues : Array Int := #[col0, col1, col2, col3, col4]
private def packed0 : Int := 0x8000000000000000077f5e1b4769997f3a7a7ffffffffffffffffb35700bd8c827bcb79b7ffffffffffffffff31b24db94d979988a677ffffffffffffffffaf4182f8ed0a2c394fe7ffffffffffffffffac4acdae62ae68f62b8
private def packed1 : Int := 0x7ffffffffffffffffb35700bd8c827bcb79b80000000000000004f57a024ab6cd82b40177fffffffffffffff4f53e52d1c401f842afb80000000000000013290055034c12c6126807ffffffffffffffed2cb284b44ac3a39743c
private def packed2 : Int := 0x7ffffffffffffffff31b24db94d979988a677fffffffffffffff4f53e52d1c401f842afb80000000000000022c47c6f699b09c29421b7ffffffffffffffca39803d1c45afc3d073780000000000000036ea6e4823599d7d91ff3
private def packed3 : Int := 0x7ffffffffffffffffaf4182f8ed0a2c394fe80000000000000013290055034c12c6126807ffffffffffffffca39803d1c45afc3d0737800000000000000681733a9836e06b5c812a7ffffffffffffff9845596012918ee7a31c2
private def packed4 : Int := 0x7ffffffffffffffffac4acdae62ae68f62b87ffffffffffffffed2cb284b44ac3a39743c80000000000000036ea6e4823599d7d91ff37ffffffffffffff9845596012918ee7a31c28000000000000006840e7322a7629836e459
private def packedValues : Array Int := #[packed0, packed1, packed2, packed3, packed4]
def table : Table 0 := ⟨fun k => colValues[k]?.getD 0, fun i => packedValues[i]?.getD 0⟩
private theorem columnOK_all : checkN 5 (columnOK 0 table) = true := by decide +kernel
private theorem rowOK_all : checkN 5 (rowOK 0 table) = true := by decide +kernel
theorem entry (i j : Nat) (hi : i < 5) (hj : j < 5) :
    PackedDot.digit (table.packed i) 5 j = FlagBound.s (List.range 5)
    (fun k => coefficient 0 i k * coefficient 0 j k) :=
  sound 0 table (by decide) (checkN_spec columnOK_all) (checkN_spec rowOK_all) i j hi hj
end TuranK4Minus.GramCache.B0
