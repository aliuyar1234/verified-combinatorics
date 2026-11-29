import ErdosGyarfas.Rows.K15Data86
import ErdosGyarfas.Rows.K15Proof85

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f18506 : RowForcing.Closed 15 s18506 :=
  checked [⟨s18505,f18505⟩] seg18506 valid18506

theorem f18507 : RowForcing.Closed 15 s18507 :=
  checked [⟨s14649,f14649⟩,⟨s18506,f18506⟩] seg18507 valid18507

theorem f18508 : RowForcing.Closed 15 s18508 :=
  checked [⟨s18507,f18507⟩] seg18508 valid18508

theorem f18509 : RowForcing.Closed 15 s18509 :=
  checked [⟨s18508,f18508⟩] seg18509 valid18509

theorem f18510 : RowForcing.Closed 15 s18510 :=
  checked [] seg18510 valid18510

theorem f18511 : RowForcing.Closed 15 s18511 :=
  checked [⟨s18510,f18510⟩] seg18511 valid18511

theorem f18512 : RowForcing.Closed 15 s18512 :=
  checked [⟨s14649,f14649⟩,⟨s18511,f18511⟩] seg18512 valid18512

theorem f18513 : RowForcing.Closed 15 s18513 :=
  checked [⟨s18504,f18504⟩,⟨s18509,f18509⟩,⟨s18512,f18512⟩] seg18513 valid18513

theorem f18514 : RowForcing.Closed 15 s18514 :=
  checked [⟨s18509,f18509⟩,⟨s18513,f18513⟩] seg18514 valid18514

theorem f18515 : RowForcing.Closed 15 s18515 :=
  checked [⟨s18504,f18504⟩,⟨s18514,f18514⟩] seg18515 valid18515

theorem f18516 : RowForcing.Closed 15 s18516 :=
  checked [⟨s13714,f13714⟩,⟨s18515,f18515⟩] seg18516 valid18516

theorem f18517 : RowForcing.Closed 15 s18517 :=
  checked [⟨s14649,f14649⟩,⟨s18516,f18516⟩] seg18517 valid18517

theorem f18518 : RowForcing.Closed 15 s18518 :=
  checked [⟨s14649,f14649⟩,⟨s18491,f18491⟩,⟨s18517,f18517⟩] seg18518 valid18518

theorem f18519 : RowForcing.Closed 15 s18519 :=
  checked [⟨s13764,f13764⟩,⟨s18323,f18323⟩,⟨s18518,f18518⟩] seg18519 valid18519

theorem f18520 : RowForcing.Closed 15 s18520 :=
  checked [⟨s17542,f17542⟩] seg18520 valid18520

theorem f18521 : RowForcing.Closed 15 s18521 :=
  checked [⟨s18520,f18520⟩,⟨s13165,f13165⟩] seg18521 valid18521

theorem f18522 : RowForcing.Closed 15 s18522 :=
  checked [⟨s18520,f18520⟩,⟨s18521,f18521⟩,⟨s13165,f13165⟩] seg18522 valid18522

theorem f18523 : RowForcing.Closed 15 s18523 :=
  checked [⟨s18323,f18323⟩,⟨s18522,f18522⟩] seg18523 valid18523

theorem f18524 : RowForcing.Closed 15 s18524 :=
  checked [⟨s10776,f10776⟩] seg18524 valid18524

theorem f18525 : RowForcing.Closed 15 s18525 :=
  checked [⟨s13714,f13714⟩,⟨s18519,f18519⟩,⟨s12993,f12993⟩,⟨s18523,f18523⟩,⟨s18524,f18524⟩] seg18525 valid18525

theorem f18526 : RowForcing.Closed 15 s18526 :=
  checked [] seg18526 valid18526

theorem f18527 : RowForcing.Closed 15 s18527 :=
  checked [⟨s18526,f18526⟩] seg18527 valid18527

theorem f18528 : RowForcing.Closed 15 s18528 :=
  checked [⟨s18415,f18415⟩,⟨s12258,f12258⟩,⟨s18527,f18527⟩] seg18528 valid18528

theorem f18529 : RowForcing.Closed 15 s18529 :=
  checked [] seg18529 valid18529

theorem f18530 : RowForcing.Closed 15 s18530 :=
  checked [⟨s14649,f14649⟩,⟨s15850,f15850⟩,⟨s6624,f6624⟩] seg18530 valid18530

theorem f18531 : RowForcing.Closed 15 s18531 :=
  checked [⟨s18529,f18529⟩,⟨s10466,f10466⟩,⟨s18530,f18530⟩] seg18531 valid18531

theorem f18532 : RowForcing.Closed 15 s18532 :=
  checked [⟨s18528,f18528⟩,⟨s18531,f18531⟩] seg18532 valid18532

theorem f18533 : RowForcing.Closed 15 s18533 :=
  checked [⟨s3954,f3954⟩,⟨s18525,f18525⟩,⟨s18323,f18323⟩,⟨s13764,f13764⟩,⟨s18532,f18532⟩] seg18533 valid18533

theorem f18534 : RowForcing.Closed 15 s18534 :=
  checked [⟨s17542,f17542⟩,⟨s14649,f14649⟩,⟨s13714,f13714⟩] seg18534 valid18534

theorem f18535 : RowForcing.Closed 15 s18535 :=
  checked [] seg18535 valid18535

theorem f18536 : RowForcing.Closed 15 s18536 :=
  checked [⟨s12993,f12993⟩] seg18536 valid18536

theorem f18537 : RowForcing.Closed 15 s18537 :=
  checked [⟨s12993,f12993⟩] seg18537 valid18537

theorem f18538 : RowForcing.Closed 15 s18538 :=
  checked [⟨s18537,f18537⟩,⟨s12993,f12993⟩] seg18538 valid18538

theorem f18539 : RowForcing.Closed 15 s18539 :=
  checked [⟨s18535,f18535⟩,⟨s12993,f12993⟩,⟨s18476,f18476⟩,⟨s18536,f18536⟩,⟨s18538,f18538⟩] seg18539 valid18539

theorem f18540 : RowForcing.Closed 15 s18540 :=
  checked [] seg18540 valid18540

theorem f18541 : RowForcing.Closed 15 s18541 :=
  checked [⟨s18540,f18540⟩,⟨s13281,f13281⟩,⟨s18415,f18415⟩] seg18541 valid18541

theorem f18542 : RowForcing.Closed 15 s18542 :=
  checked [] seg18542 valid18542

theorem f18543 : RowForcing.Closed 15 s18543 :=
  checked [⟨s18542,f18542⟩] seg18543 valid18543

theorem f18544 : RowForcing.Closed 15 s18544 :=
  checked [⟨s18543,f18543⟩,⟨s18534,f18534⟩] seg18544 valid18544

theorem f18545 : RowForcing.Closed 15 s18545 :=
  checked [] seg18545 valid18545

theorem f18546 : RowForcing.Closed 15 s18546 :=
  checked [⟨s18545,f18545⟩] seg18546 valid18546

theorem f18547 : RowForcing.Closed 15 s18547 :=
  checked [⟨s18546,f18546⟩] seg18547 valid18547

theorem f18548 : RowForcing.Closed 15 s18548 :=
  checked [] seg18548 valid18548

theorem f18549 : RowForcing.Closed 15 s18549 :=
  checked [⟨s18548,f18548⟩] seg18549 valid18549

theorem f18550 : RowForcing.Closed 15 s18550 :=
  checked [⟨s18547,f18547⟩,⟨s18549,f18549⟩] seg18550 valid18550

theorem f18551 : RowForcing.Closed 15 s18551 :=
  checked [⟨s18550,f18550⟩] seg18551 valid18551

theorem f18552 : RowForcing.Closed 15 s18552 :=
  checked [⟨s18551,f18551⟩] seg18552 valid18552

theorem f18553 : RowForcing.Closed 15 s18553 :=
  checked [⟨s18552,f18552⟩] seg18553 valid18553

theorem f18554 : RowForcing.Closed 15 s18554 :=
  checked [] seg18554 valid18554

theorem f18555 : RowForcing.Closed 15 s18555 :=
  checked [⟨s18554,f18554⟩] seg18555 valid18555

theorem f18556 : RowForcing.Closed 15 s18556 :=
  checked [⟨s18555,f18555⟩] seg18556 valid18556

theorem f18557 : RowForcing.Closed 15 s18557 :=
  checked [] seg18557 valid18557

theorem f18558 : RowForcing.Closed 15 s18558 :=
  checked [⟨s18557,f18557⟩] seg18558 valid18558

theorem f18559 : RowForcing.Closed 15 s18559 :=
  checked [⟨s18556,f18556⟩,⟨s18558,f18558⟩] seg18559 valid18559

theorem f18560 : RowForcing.Closed 15 s18560 :=
  checked [⟨s18553,f18553⟩,⟨s18559,f18559⟩] seg18560 valid18560

theorem f18561 : RowForcing.Closed 15 s18561 :=
  checked [⟨s18553,f18553⟩,⟨s18560,f18560⟩] seg18561 valid18561

theorem f18562 : RowForcing.Closed 15 s18562 :=
  checked [⟨s18553,f18553⟩,⟨s18561,f18561⟩] seg18562 valid18562

theorem f18563 : RowForcing.Closed 15 s18563 :=
  checked [⟨s17612,f17612⟩,⟨s18562,f18562⟩] seg18563 valid18563

theorem f18564 : RowForcing.Closed 15 s18564 :=
  checked [⟨s18563,f18563⟩] seg18564 valid18564

theorem f18565 : RowForcing.Closed 15 s18565 :=
  checked [⟨s17612,f17612⟩,⟨s18564,f18564⟩] seg18565 valid18565

theorem f18566 : RowForcing.Closed 15 s18566 :=
  checked [⟨s5776,f5776⟩,⟨s13165,f13165⟩,⟨s13195,f13195⟩,⟨s13501,f13501⟩,⟨s17612,f17612⟩,⟨s18219,f18219⟩,⟨s18564,f18564⟩,⟨s18565,f18565⟩] seg18566 valid18566

theorem f18567 : RowForcing.Closed 15 s18567 :=
  checked [⟨s12470,f12470⟩,⟨s17612,f17612⟩,⟨s5288,f5288⟩,⟨s18541,f18541⟩,⟨s13714,f13714⟩,⟨s18544,f18544⟩,⟨s12993,f12993⟩,⟨s13606,f13606⟩,⟨s18566,f18566⟩,⟨s10477,f10477⟩] seg18567 valid18567

theorem f18568 : RowForcing.Closed 15 s18568 :=
  checked [⟨s13606,f13606⟩,⟨s18534,f18534⟩,⟨s18539,f18539⟩,⟨s18567,f18567⟩] seg18568 valid18568

theorem f18569 : RowForcing.Closed 15 s18569 :=
  checked [⟨s5776,f5776⟩,⟨s18480,f18480⟩,⟨s12470,f12470⟩,⟨s17612,f17612⟩,⟨s14649,f14649⟩,⟨s18533,f18533⟩,⟨s18568,f18568⟩] seg18569 valid18569

theorem f18570 : RowForcing.Closed 15 s18570 :=
  checked [⟨s14709,f14709⟩] seg18570 valid18570

theorem f18571 : RowForcing.Closed 15 s18571 :=
  checked [] seg18571 valid18571

theorem f18572 : RowForcing.Closed 15 s18572 :=
  checked [⟨s14010,f14010⟩,⟨s14709,f14709⟩,⟨s18569,f18569⟩,⟨s12943,f12943⟩,⟨s18570,f18570⟩,⟨s18571,f18571⟩] seg18572 valid18572

theorem f18573 : RowForcing.Closed 15 s18573 :=
  checked [⟨s13606,f13606⟩,⟨s18572,f18572⟩] seg18573 valid18573

theorem f18574 : RowForcing.Closed 15 s18574 :=
  checked [] seg18574 valid18574

theorem f18575 : RowForcing.Closed 15 s18575 :=
  checked [⟨s12943,f12943⟩,⟨s13606,f13606⟩,⟨s18572,f18572⟩,⟨s18573,f18573⟩,⟨s18574,f18574⟩] seg18575 valid18575

theorem f18576 : RowForcing.Closed 15 s18576 :=
  checked [⟨s5634,f5634⟩,⟨s14356,f14356⟩,⟨s4090,f4090⟩,⟨s13501,f13501⟩,⟨s12842,f12842⟩,⟨s18480,f18480⟩,⟨s934,f934⟩,⟨s6325,f6325⟩,⟨s4843,f4843⟩,⟨s18323,f18323⟩,⟨s4086,f4086⟩,⟨s13281,f13281⟩,⟨s12787,f12787⟩,⟨s18525,f18525⟩,⟨s5322,f5322⟩,⟨s13764,f13764⟩,⟨s3994,f3994⟩,⟨s13195,f13195⟩,⟨s12442,f12442⟩,⟨s18476,f18476⟩,⟨s12993,f12993⟩,⟨s18569,f18569⟩,⟨s10477,f10477⟩,⟨s18572,f18572⟩,⟨s18575,f18575⟩] seg18576 valid18576

theorem f18577 : RowForcing.Closed 15 s18577 :=
  checked [] seg18577 valid18577

theorem f18578 : RowForcing.Closed 15 s18578 :=
  checked [⟨s18577,f18577⟩] seg18578 valid18578

theorem f18579 : RowForcing.Closed 15 s18579 :=
  checked [] seg18579 valid18579

theorem f18580 : RowForcing.Closed 15 s18580 :=
  checked [⟨s18579,f18579⟩] seg18580 valid18580

theorem f18581 : RowForcing.Closed 15 s18581 :=
  checked [⟨s17612,f17612⟩] seg18581 valid18581

theorem f18582 : RowForcing.Closed 15 s18582 :=
  checked [⟨s13714,f13714⟩,⟨s18578,f18578⟩,⟨s12993,f12993⟩,⟨s18580,f18580⟩,⟨s18581,f18581⟩] seg18582 valid18582

theorem f18583 : RowForcing.Closed 15 s18583 :=
  checked [⟨s13714,f13714⟩] seg18583 valid18583

theorem f18584 : RowForcing.Closed 15 s18584 :=
  checked [⟨s13606,f13606⟩] seg18584 valid18584

theorem f18585 : RowForcing.Closed 15 s18585 :=
  checked [⟨s18582,f18582⟩,⟨s18583,f18583⟩,⟨s10344,f10344⟩,⟨s18584,f18584⟩] seg18585 valid18585

theorem f18586 : RowForcing.Closed 15 s18586 :=
  checked [] seg18586 valid18586

theorem f18587 : RowForcing.Closed 15 s18587 :=
  checked [⟨s18582,f18582⟩] seg18587 valid18587

theorem f18588 : RowForcing.Closed 15 s18588 :=
  checked [] seg18588 valid18588

theorem f18589 : RowForcing.Closed 15 s18589 :=
  checked [⟨s18582,f18582⟩] seg18589 valid18589

theorem f18590 : RowForcing.Closed 15 s18590 :=
  checked [⟨s18585,f18585⟩] seg18590 valid18590

theorem f18591 : RowForcing.Closed 15 s18591 :=
  checked [⟨s18585,f18585⟩] seg18591 valid18591

theorem f18592 : RowForcing.Closed 15 s18592 :=
  checked [⟨s6791,f6791⟩,⟨s4415,f4415⟩,⟨s17542,f17542⟩,⟨s5695,f5695⟩,⟨s14649,f14649⟩,⟨s4150,f4150⟩,⟨s13606,f13606⟩,⟨s12943,f12943⟩,⟨s18582,f18582⟩,⟨s13714,f13714⟩,⟨s10776,f10776⟩,⟨s18585,f18585⟩,⟨s12993,f12993⟩,⟨s18586,f18586⟩,⟨s18587,f18587⟩,⟨s10477,f10477⟩,⟨s18588,f18588⟩,⟨s18589,f18589⟩,⟨s18590,f18590⟩,⟨s18591,f18591⟩] seg18592 valid18592

theorem f18593 : RowForcing.Closed 15 s18593 :=
  checked [] seg18593 valid18593

theorem f18594 : RowForcing.Closed 15 s18594 :=
  checked [] seg18594 valid18594

theorem f18595 : RowForcing.Closed 15 s18595 :=
  checked [] seg18595 valid18595

theorem f18596 : RowForcing.Closed 15 s18596 :=
  checked [⟨s6791,f6791⟩,⟨s13714,f13714⟩,⟨s17542,f17542⟩,⟨s14649,f14649⟩,⟨s18595,f18595⟩] seg18596 valid18596

theorem f18597 : RowForcing.Closed 15 s18597 :=
  checked [⟨s13714,f13714⟩,⟨s18593,f18593⟩,⟨s18594,f18594⟩,⟨s18596,f18596⟩] seg18597 valid18597

theorem f18598 : RowForcing.Closed 15 s18598 :=
  checked [⟨s13501,f13501⟩] seg18598 valid18598

theorem f18599 : RowForcing.Closed 15 s18599 :=
  checked [] seg18599 valid18599

theorem f18600 : RowForcing.Closed 15 s18600 :=
  checked [⟨s14649,f14649⟩,⟨s18599,f18599⟩] seg18600 valid18600

theorem f18601 : RowForcing.Closed 15 s18601 :=
  checked [⟨s10344,f10344⟩,⟨s14356,f14356⟩,⟨s18598,f18598⟩,⟨s13501,f13501⟩,⟨s18600,f18600⟩] seg18601 valid18601

theorem f18602 : RowForcing.Closed 15 s18602 :=
  checked [⟨s18415,f18415⟩] seg18602 valid18602

theorem f18603 : RowForcing.Closed 15 s18603 :=
  checked [⟨s18039,f18039⟩,⟨s18602,f18602⟩] seg18603 valid18603

theorem f18604 : RowForcing.Closed 15 s18604 :=
  checked [⟨s18603,f18603⟩] seg18604 valid18604

theorem f18605 : RowForcing.Closed 15 s18605 :=
  checked [] seg18605 valid18605

theorem f18606 : RowForcing.Closed 15 s18606 :=
  checked [⟨s18605,f18605⟩] seg18606 valid18606

theorem f18607 : RowForcing.Closed 15 s18607 :=
  checked [⟨s18576,f18576⟩,⟨s18606,f18606⟩] seg18607 valid18607

theorem f18608 : RowForcing.Closed 15 s18608 :=
  checked [] seg18608 valid18608

theorem f18609 : RowForcing.Closed 15 s18609 :=
  checked [] seg18609 valid18609

theorem f18610 : RowForcing.Closed 15 s18610 :=
  checked [⟨s18609,f18609⟩] seg18610 valid18610

theorem f18611 : RowForcing.Closed 15 s18611 :=
  checked [⟨s18608,f18608⟩,⟨s18610,f18610⟩] seg18611 valid18611

theorem f18612 : RowForcing.Closed 15 s18612 :=
  checked [⟨s17612,f17612⟩,⟨s14709,f14709⟩,⟨s18597,f18597⟩,⟨s18219,f18219⟩,⟨s18601,f18601⟩,⟨s18611,f18611⟩] seg18612 valid18612

theorem f18613 : RowForcing.Closed 15 s18613 :=
  checked [⟨s3392,f3392⟩,⟨s3430,f3430⟩,⟨s7319,f7319⟩,⟨s8241,f8241⟩,⟨s17612,f17612⟩,⟨s14709,f14709⟩,⟨s8403,f8403⟩,⟨s8461,f8461⟩,⟨s14807,f14807⟩,⟨s15850,f15850⟩,⟨s17542,f17542⟩,⟨s18597,f18597⟩,⟨s9850,f9850⟩,⟨s9866,f9866⟩,⟨s17775,f17775⟩,⟨s18039,f18039⟩,⟨s18219,f18219⟩,⟨s18601,f18601⟩,⟨s18476,f18476⟩,⟨s18576,f18576⟩,⟨s18603,f18603⟩,⟨s18604,f18604⟩,⟨s18607,f18607⟩,⟨s18612,f18612⟩] seg18613 valid18613

theorem f18614 : RowForcing.Closed 15 s18614 :=
  checked [] seg18614 valid18614

theorem f18615 : RowForcing.Closed 15 s18615 :=
  checked [] seg18615 valid18615

theorem f18616 : RowForcing.Closed 15 s18616 :=
  checked [⟨s18615,f18615⟩] seg18616 valid18616

theorem f18617 : RowForcing.Closed 15 s18617 :=
  checked [⟨s18616,f18616⟩] seg18617 valid18617

theorem f18618 : RowForcing.Closed 15 s18618 :=
  checked [⟨s18617,f18617⟩] seg18618 valid18618

theorem f18619 : RowForcing.Closed 15 s18619 :=
  checked [⟨s18618,f18618⟩] seg18619 valid18619

theorem f18620 : RowForcing.Closed 15 s18620 :=
  checked [⟨s18618,f18618⟩,⟨s18619,f18619⟩] seg18620 valid18620

theorem f18621 : RowForcing.Closed 15 s18621 :=
  checked [⟨s18614,f18614⟩,⟨s18620,f18620⟩] seg18621 valid18621

theorem f18622 : RowForcing.Closed 15 s18622 :=
  checked [⟨s18614,f18614⟩,⟨s18621,f18621⟩] seg18622 valid18622

theorem f18623 : RowForcing.Closed 15 s18623 :=
  checked [] seg18623 valid18623

theorem f18624 : RowForcing.Closed 15 s18624 :=
  checked [] seg18624 valid18624

theorem f18625 : RowForcing.Closed 15 s18625 :=
  checked [⟨s18624,f18624⟩] seg18625 valid18625

theorem f18626 : RowForcing.Closed 15 s18626 :=
  checked [⟨s18623,f18623⟩,⟨s18625,f18625⟩] seg18626 valid18626

theorem f18627 : RowForcing.Closed 15 s18627 :=
  checked [⟨s14709,f14709⟩,⟨s18626,f18626⟩] seg18627 valid18627

theorem f18628 : RowForcing.Closed 15 s18628 :=
  checked [] seg18628 valid18628

theorem f18629 : RowForcing.Closed 15 s18629 :=
  checked [] seg18629 valid18629

theorem f18630 : RowForcing.Closed 15 s18630 :=
  checked [⟨s18629,f18629⟩] seg18630 valid18630

theorem f18631 : RowForcing.Closed 15 s18631 :=
  checked [⟨s18628,f18628⟩,⟨s18630,f18630⟩] seg18631 valid18631

theorem f18632 : RowForcing.Closed 15 s18632 :=
  checked [⟨s18627,f18627⟩,⟨s17542,f17542⟩,⟨s18631,f18631⟩] seg18632 valid18632

theorem f18633 : RowForcing.Closed 15 s18633 :=
  checked [⟨s18597,f18597⟩] seg18633 valid18633

theorem f18634 : RowForcing.Closed 15 s18634 :=
  checked [⟨s14709,f14709⟩,⟨s18601,f18601⟩,⟨s18597,f18597⟩] seg18634 valid18634

theorem f18635 : RowForcing.Closed 15 s18635 :=
  checked [⟨s14709,f14709⟩,⟨s18601,f18601⟩,⟨s17542,f17542⟩,⟨s18597,f18597⟩,⟨s18634,f18634⟩] seg18635 valid18635

theorem f18636 : RowForcing.Closed 15 s18636 :=
  checked [⟨s18597,f18597⟩,⟨s18633,f18633⟩,⟨s18632,f18632⟩,⟨s18635,f18635⟩] seg18636 valid18636

theorem f18637 : RowForcing.Closed 15 s18637 :=
  checked [⟨s18597,f18597⟩,⟨s18632,f18632⟩,⟨s18633,f18633⟩,⟨s18636,f18636⟩] seg18637 valid18637

theorem f18638 : RowForcing.Closed 15 s18638 :=
  checked [⟨s18597,f18597⟩,⟨s18637,f18637⟩] seg18638 valid18638

theorem f18639 : RowForcing.Closed 15 s18639 :=
  checked [⟨s17542,f17542⟩,⟨s18597,f18597⟩,⟨s18613,f18613⟩,⟨s18576,f18576⟩] seg18639 valid18639

theorem f18640 : RowForcing.Closed 15 s18640 :=
  checked [⟨s18597,f18597⟩,⟨s18415,f18415⟩,⟨s18576,f18576⟩] seg18640 valid18640

theorem f18641 : RowForcing.Closed 15 s18641 :=
  checked [⟨s8461,f8461⟩,⟨s14807,f14807⟩,⟨s17542,f17542⟩,⟨s18597,f18597⟩,⟨s18415,f18415⟩,⟨s18613,f18613⟩,⟨s18576,f18576⟩,⟨s18622,f18622⟩,⟨s18639,f18639⟩,⟨s18640,f18640⟩] seg18641 valid18641

theorem f18642 : RowForcing.Closed 15 s18642 :=
  checked [] seg18642 valid18642

theorem f18643 : RowForcing.Closed 15 s18643 :=
  checked [⟨s18642,f18642⟩] seg18643 valid18643

theorem f18644 : RowForcing.Closed 15 s18644 :=
  checked [⟨s18643,f18643⟩] seg18644 valid18644

theorem f18645 : RowForcing.Closed 15 s18645 :=
  checked [] seg18645 valid18645

theorem f18646 : RowForcing.Closed 15 s18646 :=
  checked [⟨s18645,f18645⟩] seg18646 valid18646

theorem f18647 : RowForcing.Closed 15 s18647 :=
  checked [⟨s18646,f18646⟩] seg18647 valid18647

theorem f18648 : RowForcing.Closed 15 s18648 :=
  checked [] seg18648 valid18648

theorem f18649 : RowForcing.Closed 15 s18649 :=
  checked [⟨s18648,f18648⟩] seg18649 valid18649

theorem f18650 : RowForcing.Closed 15 s18650 :=
  checked [⟨s18649,f18649⟩] seg18650 valid18650

theorem f18651 : RowForcing.Closed 15 s18651 :=
  checked [] seg18651 valid18651

theorem f18652 : RowForcing.Closed 15 s18652 :=
  checked [⟨s18651,f18651⟩] seg18652 valid18652

theorem f18653 : RowForcing.Closed 15 s18653 :=
  checked [⟨s18652,f18652⟩] seg18653 valid18653

theorem f18654 : RowForcing.Closed 15 s18654 :=
  checked [⟨s12993,f12993⟩] seg18654 valid18654

theorem f18655 : RowForcing.Closed 15 s18655 :=
  checked [⟨s13714,f13714⟩,⟨s18653,f18653⟩,⟨s18654,f18654⟩] seg18655 valid18655

theorem f18656 : RowForcing.Closed 15 s18656 :=
  checked [] seg18656 valid18656

theorem f18657 : RowForcing.Closed 15 s18657 :=
  checked [⟨s18656,f18656⟩] seg18657 valid18657

theorem f18658 : RowForcing.Closed 15 s18658 :=
  checked [⟨s18655,f18655⟩,⟨s18657,f18657⟩] seg18658 valid18658

theorem f18659 : RowForcing.Closed 15 s18659 :=
  checked [] seg18659 valid18659

theorem f18660 : RowForcing.Closed 15 s18660 :=
  checked [⟨s18659,f18659⟩] seg18660 valid18660

theorem f18661 : RowForcing.Closed 15 s18661 :=
  checked [⟨s18655,f18655⟩,⟨s18660,f18660⟩] seg18661 valid18661

theorem f18662 : RowForcing.Closed 15 s18662 :=
  checked [] seg18662 valid18662

theorem f18663 : RowForcing.Closed 15 s18663 :=
  checked [⟨s18662,f18662⟩] seg18663 valid18663

theorem f18664 : RowForcing.Closed 15 s18664 :=
  checked [⟨s18655,f18655⟩,⟨s18663,f18663⟩] seg18664 valid18664

theorem f18665 : RowForcing.Closed 15 s18665 :=
  checked [] seg18665 valid18665

theorem f18666 : RowForcing.Closed 15 s18666 :=
  checked [] seg18666 valid18666

theorem f18667 : RowForcing.Closed 15 s18667 :=
  checked [⟨s18666,f18666⟩] seg18667 valid18667

theorem f18668 : RowForcing.Closed 15 s18668 :=
  checked [⟨s18667,f18667⟩] seg18668 valid18668

theorem f18669 : RowForcing.Closed 15 s18669 :=
  checked [⟨s18668,f18668⟩] seg18669 valid18669

theorem f18670 : RowForcing.Closed 15 s18670 :=
  checked [⟨s18669,f18669⟩] seg18670 valid18670

theorem f18671 : RowForcing.Closed 15 s18671 :=
  checked [⟨s18670,f18670⟩] seg18671 valid18671

theorem f18672 : RowForcing.Closed 15 s18672 :=
  checked [⟨s18671,f18671⟩] seg18672 valid18672

theorem f18673 : RowForcing.Closed 15 s18673 :=
  checked [⟨s17542,f17542⟩,⟨s18672,f18672⟩,⟨s18219,f18219⟩] seg18673 valid18673

theorem f18674 : RowForcing.Closed 15 s18674 :=
  checked [⟨s18665,f18665⟩,⟨s17542,f17542⟩,⟨s18673,f18673⟩] seg18674 valid18674

theorem f18675 : RowForcing.Closed 15 s18675 :=
  checked [] seg18675 valid18675

theorem f18676 : RowForcing.Closed 15 s18676 :=
  checked [⟨s18675,f18675⟩] seg18676 valid18676

theorem f18677 : RowForcing.Closed 15 s18677 :=
  checked [⟨s18676,f18676⟩] seg18677 valid18677

theorem f18678 : RowForcing.Closed 15 s18678 :=
  checked [⟨s5634,f5634⟩,⟨s18677,f18677⟩] seg18678 valid18678

theorem f18679 : RowForcing.Closed 15 s18679 :=
  checked [⟨s17542,f17542⟩,⟨s18678,f18678⟩] seg18679 valid18679

theorem f18680 : RowForcing.Closed 15 s18680 :=
  checked [⟨s14709,f14709⟩,⟨s18674,f18674⟩,⟨s18679,f18679⟩] seg18680 valid18680

theorem f18681 : RowForcing.Closed 15 s18681 :=
  checked [⟨s17542,f17542⟩,⟨s13764,f13764⟩] seg18681 valid18681

theorem f18682 : RowForcing.Closed 15 s18682 :=
  checked [⟨s18681,f18681⟩,⟨s18680,f18680⟩] seg18682 valid18682

theorem f18683 : RowForcing.Closed 15 s18683 :=
  checked [⟨s14649,f14649⟩,⟨s18680,f18680⟩,⟨s18682,f18682⟩,⟨s10776,f10776⟩] seg18683 valid18683

theorem f18684 : RowForcing.Closed 15 s18684 :=
  checked [⟨s6791,f6791⟩,⟨s17542,f17542⟩,⟨s14649,f14649⟩,⟨s18680,f18680⟩,⟨s14709,f14709⟩,⟨s18682,f18682⟩,⟨s13714,f13714⟩,⟨s18683,f18683⟩,⟨s10776,f10776⟩] seg18684 valid18684

theorem f18685 : RowForcing.Closed 15 s18685 :=
  checked [⟨s13714,f13714⟩,⟨s18644,f18644⟩,⟨s18647,f18647⟩,⟨s18650,f18650⟩,⟨s18655,f18655⟩,⟨s18658,f18658⟩,⟨s18661,f18661⟩,⟨s18664,f18664⟩,⟨s18684,f18684⟩] seg18685 valid18685

theorem f18686 : RowForcing.Closed 15 s18686 :=
  checked [⟨s13714,f13714⟩,⟨s18644,f18644⟩,⟨s18647,f18647⟩,⟨s18650,f18650⟩,⟨s18655,f18655⟩,⟨s18658,f18658⟩,⟨s18661,f18661⟩,⟨s18664,f18664⟩,⟨s18685,f18685⟩] seg18686 valid18686

theorem f18687 : RowForcing.Closed 15 s18687 :=
  checked [⟨s8241,f8241⟩,⟨s14709,f14709⟩,⟨s15850,f15850⟩,⟨s18597,f18597⟩,⟨s3500,f3500⟩,⟨s9397,f9397⟩,⟨s9713,f9713⟩,⟨s17612,f17612⟩,⟨s10176,f10176⟩,⟨s18039,f18039⟩,⟨s18077,f18077⟩,⟨s18601,f18601⟩,⟨s10285,f10285⟩,⟨s18323,f18323⟩,⟨s18415,f18415⟩,⟨s18613,f18613⟩,⟨s18592,f18592⟩,⟨s18641,f18641⟩,⟨s18686,f18686⟩] seg18687 valid18687

theorem f18688 : RowForcing.Closed 15 s18688 :=
  checked [⟨s646,f646⟩,⟨s3392,f3392⟩,⟨s3430,f3430⟩,⟨s7319,f7319⟩,⟨s3466,f3466⟩,⟨s8241,f8241⟩,⟨s8353,f8353⟩,⟨s14709,f14709⟩,⟨s3480,f3480⟩,⟨s8403,f8403⟩,⟨s8461,f8461⟩,⟨s14807,f14807⟩,⟨s8495,f8495⟩,⟨s15850,f15850⟩,⟨s17542,f17542⟩,⟨s18597,f18597⟩,⟨s3509,f3509⟩,⟨s9850,f9850⟩,⟨s9866,f9866⟩,⟨s17775,f17775⟩,⟨s10239,f10239⟩,⟨s18039,f18039⟩,⟨s18219,f18219⟩,⟨s18601,f18601⟩,⟨s18592,f18592⟩,⟨s18476,f18476⟩,⟨s18622,f18622⟩,⟨s18638,f18638⟩,⟨s18641,f18641⟩,⟨s18687,f18687⟩] seg18688 valid18688

theorem f18689 : RowForcing.Closed 15 s18689 :=
  checked [⟨s8241,f8241⟩,⟨s14709,f14709⟩,⟨s15850,f15850⟩,⟨s18597,f18597⟩,⟨s3500,f3500⟩,⟨s9397,f9397⟩,⟨s9713,f9713⟩,⟨s17612,f17612⟩,⟨s10176,f10176⟩,⟨s18039,f18039⟩,⟨s18077,f18077⟩,⟨s18601,f18601⟩,⟨s10285,f10285⟩,⟨s18323,f18323⟩,⟨s18415,f18415⟩,⟨s18613,f18613⟩,⟨s18592,f18592⟩,⟨s18641,f18641⟩,⟨s18688,f18688⟩] seg18689 valid18689

private noncomputable def facts18690 : List (RowForcing.Fact 15) := [⟨s646,f646⟩,⟨s3392,f3392⟩,⟨s3430,f3430⟩,⟨s7319,f7319⟩,⟨s3466,f3466⟩,⟨s8241,f8241⟩,⟨s8353,f8353⟩,⟨s14709,f14709⟩,⟨s3480,f3480⟩,⟨s8403,f8403⟩,⟨s8461,f8461⟩,⟨s14807,f14807⟩,⟨s8495,f8495⟩,⟨s15850,f15850⟩,⟨s17542,f17542⟩,⟨s18597,f18597⟩,⟨s3500,f3500⟩,⟨s9397,f9397⟩,⟨s9713,f9713⟩,⟨s17612,f17612⟩,⟨s3509,f3509⟩,⟨s9850,f9850⟩,⟨s9866,f9866⟩,⟨s17775,f17775⟩,⟨s10176,f10176⟩,⟨s10239,f10239⟩,⟨s18039,f18039⟩,⟨s18077,f18077⟩,⟨s18219,f18219⟩,⟨s18601,f18601⟩,⟨s10285,f10285⟩,⟨s18323,f18323⟩,⟨s18415,f18415⟩,⟨s18613,f18613⟩,⟨s10344,f10344⟩,⟨s18476,f18476⟩,⟨s18576,f18576⟩,⟨s18622,f18622⟩,⟨s18592,f18592⟩,⟨s18638,f18638⟩,⟨s18641,f18641⟩,⟨s18688,f18688⟩,⟨s18689,f18689⟩]
theorem f18690 : RowForcing.Closed 15 s18690 :=
  checked facts18690 seg18690 valid18690

theorem f18691 : RowForcing.Closed 15 s18691 :=
  checked [⟨s18576,f18576⟩] seg18691 valid18691

theorem f18692 : RowForcing.Closed 15 s18692 :=
  checked [⟨s18691,f18691⟩] seg18692 valid18692

theorem f18693 : RowForcing.Closed 15 s18693 :=
  checked [⟨s18691,f18691⟩,⟨s18692,f18692⟩] seg18693 valid18693

theorem f18694 : RowForcing.Closed 15 s18694 :=
  checked [] seg18694 valid18694

theorem f18695 : RowForcing.Closed 15 s18695 :=
  checked [⟨s18694,f18694⟩,⟨s18576,f18576⟩] seg18695 valid18695

theorem f18696 : RowForcing.Closed 15 s18696 :=
  checked [⟨s17612,f17612⟩] seg18696 valid18696

theorem f18697 : RowForcing.Closed 15 s18697 :=
  checked [⟨s18696,f18696⟩,⟨s17612,f17612⟩] seg18697 valid18697

theorem f18698 : RowForcing.Closed 15 s18698 :=
  checked [⟨s18697,f18697⟩] seg18698 valid18698

theorem f18699 : RowForcing.Closed 15 s18699 :=
  checked [⟨s18698,f18698⟩] seg18699 valid18699

theorem f18700 : RowForcing.Closed 15 s18700 :=
  checked [⟨s18699,f18699⟩] seg18700 valid18700

theorem f18701 : RowForcing.Closed 15 s18701 :=
  checked [⟨s5695,f5695⟩,⟨s13714,f13714⟩] seg18701 valid18701

theorem f18702 : RowForcing.Closed 15 s18702 :=
  checked [⟨s5695,f5695⟩,⟨s18701,f18701⟩,⟨s13714,f13714⟩] seg18702 valid18702

theorem f18703 : RowForcing.Closed 15 s18703 :=
  checked [⟨s18702,f18702⟩] seg18703 valid18703

theorem f18704 : RowForcing.Closed 15 s18704 :=
  checked [⟨s18703,f18703⟩] seg18704 valid18704

theorem f18705 : RowForcing.Closed 15 s18705 :=
  checked [] seg18705 valid18705

theorem f18706 : RowForcing.Closed 15 s18706 :=
  checked [⟨s18705,f18705⟩] seg18706 valid18706

theorem f18707 : RowForcing.Closed 15 s18707 :=
  checked [⟨s18706,f18706⟩] seg18707 valid18707

theorem f18708 : RowForcing.Closed 15 s18708 :=
  checked [⟨s18707,f18707⟩] seg18708 valid18708

theorem f18709 : RowForcing.Closed 15 s18709 :=
  checked [⟨s18708,f18708⟩] seg18709 valid18709

theorem f18710 : RowForcing.Closed 15 s18710 :=
  checked [⟨s18709,f18709⟩] seg18710 valid18710

theorem f18711 : RowForcing.Closed 15 s18711 :=
  checked [⟨s18710,f18710⟩] seg18711 valid18711

theorem f18712 : RowForcing.Closed 15 s18712 :=
  checked [⟨s18711,f18711⟩,⟨s17612,f17612⟩] seg18712 valid18712

theorem f18713 : RowForcing.Closed 15 s18713 :=
  checked [⟨s18712,f18712⟩,⟨s17612,f17612⟩] seg18713 valid18713

theorem f18714 : RowForcing.Closed 15 s18714 :=
  checked [⟨s18713,f18713⟩] seg18714 valid18714

theorem f18715 : RowForcing.Closed 15 s18715 :=
  checked [⟨s18714,f18714⟩] seg18715 valid18715

theorem f18716 : RowForcing.Closed 15 s18716 :=
  checked [⟨s18219,f18219⟩,⟨s18715,f18715⟩,⟨s13714,f13714⟩] seg18716 valid18716

theorem f18717 : RowForcing.Closed 15 s18717 :=
  checked [⟨s18716,f18716⟩,⟨s13714,f13714⟩] seg18717 valid18717

theorem f18718 : RowForcing.Closed 15 s18718 :=
  checked [⟨s18717,f18717⟩,⟨s18716,f18716⟩,⟨s13714,f13714⟩] seg18718 valid18718

theorem f18719 : RowForcing.Closed 15 s18719 :=
  checked [⟨s18700,f18700⟩,⟨s18704,f18704⟩,⟨s18716,f18716⟩,⟨s18718,f18718⟩] seg18719 valid18719

theorem f18720 : RowForcing.Closed 15 s18720 :=
  checked [⟨s18690,f18690⟩,⟨s18700,f18700⟩,⟨s18704,f18704⟩,⟨s18719,f18719⟩] seg18720 valid18720

theorem f18721 : RowForcing.Closed 15 s18721 :=
  checked [⟨s18690,f18690⟩,⟨s14649,f14649⟩,⟨s18576,f18576⟩] seg18721 valid18721

theorem f18722 : RowForcing.Closed 15 s18722 :=
  checked [⟨s13281,f13281⟩,⟨s18695,f18695⟩,⟨s14649,f14649⟩,⟨s18720,f18720⟩,⟨s5695,f5695⟩,⟨s18721,f18721⟩] seg18722 valid18722

theorem f18723 : RowForcing.Closed 15 s18723 :=
  checked [⟨s13714,f13714⟩,⟨s18693,f18693⟩,⟨s18722,f18722⟩] seg18723 valid18723

theorem f18724 : RowForcing.Closed 15 s18724 :=
  checked [⟨s10776,f10776⟩,⟨s18592,f18592⟩] seg18724 valid18724

theorem f18725 : RowForcing.Closed 15 s18725 :=
  checked [] seg18725 valid18725

theorem f18726 : RowForcing.Closed 15 s18726 :=
  checked [⟨s18039,f18039⟩,⟨s3990,f3990⟩] seg18726 valid18726

theorem f18727 : RowForcing.Closed 15 s18727 :=
  checked [⟨s12993,f12993⟩,⟨s18726,f18726⟩] seg18727 valid18727

theorem f18728 : RowForcing.Closed 15 s18728 :=
  checked [⟨s7319,f7319⟩,⟨s18725,f18725⟩,⟨s14807,f14807⟩,⟨s18727,f18727⟩] seg18728 valid18728

theorem f18729 : RowForcing.Closed 15 s18729 :=
  checked [⟨s18725,f18725⟩,⟨s18728,f18728⟩] seg18729 valid18729

theorem f18730 : RowForcing.Closed 15 s18730 :=
  checked [] seg18730 valid18730

theorem f18731 : RowForcing.Closed 15 s18731 :=
  checked [] seg18731 valid18731

theorem f18732 : RowForcing.Closed 15 s18732 :=
  checked [] seg18732 valid18732

theorem f18733 : RowForcing.Closed 15 s18733 :=
  checked [⟨s18731,f18731⟩,⟨s18732,f18732⟩] seg18733 valid18733

theorem f18734 : RowForcing.Closed 15 s18734 :=
  checked [⟨s18731,f18731⟩,⟨s18733,f18733⟩] seg18734 valid18734

theorem f18735 : RowForcing.Closed 15 s18735 :=
  checked [⟨s13165,f13165⟩,⟨s18730,f18730⟩,⟨s18734,f18734⟩] seg18735 valid18735

theorem f18736 : RowForcing.Closed 15 s18736 :=
  checked [] seg18736 valid18736

theorem f18737 : RowForcing.Closed 15 s18737 :=
  checked [⟨s18736,f18736⟩,⟨s12787,f12787⟩,⟨s13764,f13764⟩] seg18737 valid18737

theorem f18738 : RowForcing.Closed 15 s18738 :=
  checked [⟨s13165,f13165⟩,⟨s18735,f18735⟩,⟨s13764,f13764⟩,⟨s18737,f18737⟩] seg18738 valid18738

theorem f18739 : RowForcing.Closed 15 s18739 :=
  checked [⟨s18576,f18576⟩] seg18739 valid18739

theorem f18740 : RowForcing.Closed 15 s18740 :=
  checked [⟨s18576,f18576⟩,⟨s13606,f13606⟩,⟨s14649,f14649⟩,⟨s18739,f18739⟩] seg18740 valid18740

theorem f18741 : RowForcing.Closed 15 s18741 :=
  checked [] seg18741 valid18741

theorem f18742 : RowForcing.Closed 15 s18742 :=
  checked [] seg18742 valid18742

theorem f18743 : RowForcing.Closed 15 s18743 :=
  checked [⟨s18742,f18742⟩] seg18743 valid18743

theorem f18744 : RowForcing.Closed 15 s18744 :=
  checked [⟨s18743,f18743⟩] seg18744 valid18744

theorem f18745 : RowForcing.Closed 15 s18745 :=
  checked [⟨s5695,f5695⟩] seg18745 valid18745

theorem f18746 : RowForcing.Closed 15 s18746 :=
  checked [⟨s5695,f5695⟩,⟨s18745,f18745⟩] seg18746 valid18746

theorem f18747 : RowForcing.Closed 15 s18747 :=
  checked [⟨s18746,f18746⟩] seg18747 valid18747

theorem f18748 : RowForcing.Closed 15 s18748 :=
  checked [⟨s18747,f18747⟩] seg18748 valid18748

theorem f18749 : RowForcing.Closed 15 s18749 :=
  checked [⟨s13714,f13714⟩] seg18749 valid18749

theorem f18750 : RowForcing.Closed 15 s18750 :=
  checked [⟨s13714,f13714⟩,⟨s18749,f18749⟩] seg18750 valid18750

theorem f18751 : RowForcing.Closed 15 s18751 :=
  checked [⟨s18748,f18748⟩,⟨s18750,f18750⟩] seg18751 valid18751

theorem f18752 : RowForcing.Closed 15 s18752 :=
  checked [⟨s18741,f18741⟩,⟨s13714,f13714⟩,⟨s18744,f18744⟩,⟨s18751,f18751⟩] seg18752 valid18752

theorem f18753 : RowForcing.Closed 15 s18753 :=
  checked [⟨s13606,f13606⟩,⟨s12943,f12943⟩] seg18753 valid18753

theorem f18754 : RowForcing.Closed 15 s18754 :=
  checked [⟨s13281,f13281⟩,⟨s18740,f18740⟩,⟨s14649,f14649⟩,⟨s18752,f18752⟩,⟨s12993,f12993⟩,⟨s13606,f13606⟩,⟨s18753,f18753⟩] seg18754 valid18754

theorem f18755 : RowForcing.Closed 15 s18755 :=
  checked [⟨s18576,f18576⟩] seg18755 valid18755

theorem f18756 : RowForcing.Closed 15 s18756 :=
  checked [⟨s18576,f18576⟩,⟨s18755,f18755⟩] seg18756 valid18756

theorem f18757 : RowForcing.Closed 15 s18757 :=
  checked [] seg18757 valid18757

theorem f18758 : RowForcing.Closed 15 s18758 :=
  checked [⟨s12993,f12993⟩] seg18758 valid18758

theorem f18759 : RowForcing.Closed 15 s18759 :=
  checked [⟨s18758,f18758⟩,⟨s12993,f12993⟩] seg18759 valid18759

theorem f18760 : RowForcing.Closed 15 s18760 :=
  checked [⟨s18759,f18759⟩] seg18760 valid18760

theorem f18761 : RowForcing.Closed 15 s18761 :=
  checked [⟨s13606,f13606⟩] seg18761 valid18761

theorem f18762 : RowForcing.Closed 15 s18762 :=
  checked [⟨s18761,f18761⟩,⟨s13606,f13606⟩] seg18762 valid18762

theorem f18763 : RowForcing.Closed 15 s18763 :=
  checked [⟨s18760,f18760⟩,⟨s18762,f18762⟩] seg18763 valid18763

theorem f18764 : RowForcing.Closed 15 s18764 :=
  checked [⟨s18592,f18592⟩,⟨s18757,f18757⟩,⟨s18763,f18763⟩] seg18764 valid18764

theorem f18765 : RowForcing.Closed 15 s18765 :=
  checked [⟨s18756,f18756⟩,⟨s18764,f18764⟩] seg18765 valid18765

theorem f18766 : RowForcing.Closed 15 s18766 :=
  checked [] seg18766 valid18766

theorem f18767 : RowForcing.Closed 15 s18767 :=
  checked [] seg18767 valid18767

theorem f18768 : RowForcing.Closed 15 s18768 :=
  checked [⟨s12943,f12943⟩,⟨s18767,f18767⟩] seg18768 valid18768

theorem f18769 : RowForcing.Closed 15 s18769 :=
  checked [⟨s17542,f17542⟩,⟨s18768,f18768⟩] seg18769 valid18769

theorem f18770 : RowForcing.Closed 15 s18770 :=
  checked [⟨s18769,f18769⟩] seg18770 valid18770

theorem f18771 : RowForcing.Closed 15 s18771 :=
  checked [⟨s10285,f10285⟩,⟨s18770,f18770⟩,⟨s14649,f14649⟩] seg18771 valid18771

end ErdosGyarfas.Rows.K15
