import MMSConjecture.SignBlock35P17Part0001
namespace MMSConjecture.SignBlockN35P17
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e410 (.split e1446 (.split e1499 (.leaf [⟨2,e115⟩,⟨2,e409⟩,⟨4,e1577⟩,⟨2,e1626⟩,⟨1,e1631⟩] []) (.leaf [⟨1,e123⟩,⟨1,e414⟩,⟨1,e1499⟩,⟨1,e1588⟩,⟨1,e1633⟩] [])) (.leaf [⟨1,e125⟩,⟨1,e416⟩,⟨1,e1446⟩,⟨1,e1562⟩] [])) (.split e123 (.split e1732 (.split e409 (.leaf [⟨2,e125⟩,⟨2,e410⟩,⟨2,e1491⟩,⟨1,e1546⟩,⟨2,e1651⟩,⟨2,e1821⟩,⟨2,e1836⟩] []) (.split e1339 (.split e117 (.split e119 (.split e126 (.split e1829 (.split e127 (.split e1397 (.split e53 (.split e55 (.leaf [⟨1,e409⟩,⟨1,e410⟩,⟨1,e1047⟩,⟨3,e1767⟩,⟨1,e1782⟩] []) (.leaf [⟨1,e55⟩,⟨1,e408⟩,⟨1,e1538⟩,⟨2,e1770⟩,⟨2,e1816⟩] [])) (.leaf [⟨2,e53⟩,⟨2,e410⟩,⟨1,e1468⟩,⟨1,e1491⟩,⟨3,e1623⟩,⟨2,e1837⟩] [])) (.leaf [⟨4,e408⟩,⟨2,e1397⟩,⟨1,e1528⟩,⟨2,e1624⟩,⟨2,e1629⟩] [])) (.leaf [⟨2,e127⟩,⟨2,e408⟩,⟨2,e1497⟩,⟨1,e1579⟩,⟨2,e1599⟩,⟨2,e1603⟩] [])) (.leaf [⟨2,e104⟩,⟨2,e408⟩,⟨1,e1553⟩,⟨1,e1575⟩,⟨1,e1604⟩,⟨1,e1608⟩,⟨2,e1829⟩] [])) (.leaf [⟨1,e126⟩,⟨1,e410⟩,⟨1,e1503⟩,⟨1,e1632⟩,⟨1,e1636⟩] [])) (.leaf [⟨2,e119⟩,⟨2,e409⟩,⟨1,e1582⟩,⟨1,e1588⟩,⟨1,e1614⟩,⟨1,e1637⟩,⟨1,e1668⟩] [])) (.leaf [⟨1,e117⟩,⟨1,e409⟩,⟨1,e1586⟩,⟨1,e1615⟩] [])) (.leaf [⟨1,e409⟩,⟨1,e410⟩,⟨1,e1339⟩,⟨1,e1638⟩] []))) (.leaf [⟨1,e244⟩,⟨2,e412⟩,⟨2,e1732⟩] [])) (.split e1477 (.split e1492 (.split e409 (.split e1509 (.split e181 (.leaf [⟨1,e183⟩,⟨2,e410⟩,⟨3,e1742⟩] []) (.leaf [⟨2,e112⟩,⟨4,e181⟩,⟨6,e410⟩,⟨3,e1622⟩,⟨4,e1826⟩] [])) (.leaf [⟨1,e122⟩,⟨1,e410⟩,⟨1,e1509⟩,⟨1,e1636⟩,⟨1,e1659⟩] [])) (.split e1812 (.split e1333 .stored (.leaf [⟨1,e409⟩,⟨1,e410⟩,⟨1,e1333⟩,⟨1,e1648⟩] [])) (.leaf [⟨1,e409⟩,⟨1,e410⟩,⟨2,e1812⟩] []))) (.leaf [⟨1,e123⟩,⟨1,e410⟩,⟨3,e1492⟩] [])) (.leaf [⟨1,e123⟩,⟨1,e410⟩,⟨2,e1477⟩] []))))
private def table : List (Entry scheme) := [m53,m55,m104,m112,m115,m117,m119,m122,m123,m125,m126,m127,m181,m183,m244,m408,m409,m410,m412,m414,m416,m1047,m1333,m1339,m1397,m1446,m1468,m1477,m1491,m1492,m1497,m1499,m1503,m1509,m1528,m1538,m1546,m1553,m1562,m1575,m1577,m1579,m1582,m1586,m1588,m1599,m1603,m1604,m1608,m1614,m1615,m1622,m1623,m1624,m1626,m1629,m1631,m1632,m1633,m1636,m1637,m1638,m1648,m1651,m1659,m1668,m1732,m1742,m1767,m1770,m1782,m1812,m1816,m1821,m1826,m1829,m1836,m1837]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e1333,e1812,e1492,e1477],[e409,e123,e410]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignBlockN35P17
