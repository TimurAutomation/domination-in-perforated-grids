module

public import FrameRelaxedBatch1

@[expose] public section

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum80_0 : Cert (base vs cs) := Cert.plusRel relZero (input 80) PerforatedGridProofFrameADDI.tr83 PerforatedGridProofFrameADDI.rrel3357
def relSum80_1 : Cert (base vs cs) := Cert.plusRel relSum80_0 (input 545) PerforatedGridProofFrameADDI.tr3365 PerforatedGridProofFrameADDI.rrel3359
def relSum80_2 : Cert (base vs cs) := Cert.plusRel relSum80_1 (input 546) PerforatedGridProofFrameADDI.tr3368 PerforatedGridProofFrameADDI.rrel3366
def relSum80_3 : Cert (base vs cs) := Cert.plusRel relSum80_2 (input 547) PerforatedGridProofFrameADDI.tr3374 PerforatedGridProofFrameADDI.rrel3381
def relSum80_4 : Cert (base vs cs) := Cert.plusRel relSum80_3 (input 934) PerforatedGridProofFrameADDI.tr3376 PerforatedGridProofFrameADDI.rrel3390
def relSum80_5 : Cert (base vs cs) := Cert.plusRel relSum80_4 (input 935) PerforatedGridProofFrameADDI.tr3379 PerforatedGridProofFrameADDI.rrel3394
def g80 : Cert (base vs cs) := Cert.minRel 80 relSum80_5 PerforatedGridProofFrameADDI.tr3373 PerforatedGridProofFrameADDI.tr3378 PerforatedGridProofFrameADDI.tr3389 (by rfl) PerforatedGridProofFrameADDI.rrel3407
def relSum81_0 : Cert (base vs cs) := Cert.plusRel relZero (input 81) PerforatedGridProofFrameADDI.tr84 PerforatedGridProofFrameADDI.rrel3408
def relSum81_1 : Cert (base vs cs) := Cert.plusRel relSum81_0 (input 508) PerforatedGridProofFrameADDI.tr3390 PerforatedGridProofFrameADDI.rrel3412
def relSum81_2 : Cert (base vs cs) := Cert.plusRel relSum81_1 (input 509) PerforatedGridProofFrameADDI.tr3392 PerforatedGridProofFrameADDI.rrel3418
def relSum81_3 : Cert (base vs cs) := Cert.plusRel relSum81_2 (input 510) PerforatedGridProofFrameADDI.tr3396 PerforatedGridProofFrameADDI.rrel3424
def relSum81_4 : Cert (base vs cs) := Cert.plusRel relSum81_3 (input 885) PerforatedGridProofFrameADDI.tr3398 PerforatedGridProofFrameADDI.rrel3430
def relSum81_5 : Cert (base vs cs) := Cert.plusRel relSum81_4 (input 887) PerforatedGridProofFrameADDI.tr3400 PerforatedGridProofFrameADDI.rrel3434
def g81 : Cert (base vs cs) := Cert.minRel 81 relSum81_5 PerforatedGridProofFrameADDI.tr3395 PerforatedGridProofFrameADDI.tr3399 PerforatedGridProofFrameADDI.tr3405 (by rfl) PerforatedGridProofFrameADDI.rrel3443
def relSum82_0 : Cert (base vs cs) := Cert.plusRel relZero (input 82) PerforatedGridProofFrameADDI.tr85 PerforatedGridProofFrameADDI.rrel3444
def relSum82_1 : Cert (base vs cs) := Cert.plusRel relSum82_0 (input 548) PerforatedGridProofFrameADDI.tr3406 PerforatedGridProofFrameADDI.rrel3446
def relSum82_2 : Cert (base vs cs) := Cert.plusRel relSum82_1 (input 549) PerforatedGridProofFrameADDI.tr3408 PerforatedGridProofFrameADDI.rrel3452
def relSum82_3 : Cert (base vs cs) := Cert.plusRel relSum82_2 (input 550) PerforatedGridProofFrameADDI.tr3412 PerforatedGridProofFrameADDI.rrel3458
def relSum82_4 : Cert (base vs cs) := Cert.plusRel relSum82_3 (input 937) PerforatedGridProofFrameADDI.tr3414 PerforatedGridProofFrameADDI.rrel3464
def relSum82_5 : Cert (base vs cs) := Cert.plusRel relSum82_4 (input 938) PerforatedGridProofFrameADDI.tr3416 PerforatedGridProofFrameADDI.rrel3468
def g82 : Cert (base vs cs) := Cert.minRel 82 relSum82_5 PerforatedGridProofFrameADDI.tr3411 PerforatedGridProofFrameADDI.tr3415 PerforatedGridProofFrameADDI.tr3421 (by rfl) PerforatedGridProofFrameADDI.rrel3475
def relSum83_0 : Cert (base vs cs) := Cert.plusRel relZero (input 83) PerforatedGridProofFrameADDI.tr86 PerforatedGridProofFrameADDI.rrel3476
def relSum83_1 : Cert (base vs cs) := Cert.plusRel relSum83_0 (input 511) PerforatedGridProofFrameADDI.tr3422 PerforatedGridProofFrameADDI.rrel3480
def relSum83_2 : Cert (base vs cs) := Cert.plusRel relSum83_1 (input 512) PerforatedGridProofFrameADDI.tr3426 PerforatedGridProofFrameADDI.rrel3488
def relSum83_3 : Cert (base vs cs) := Cert.plusRel relSum83_2 (input 513) PerforatedGridProofFrameADDI.tr3430 PerforatedGridProofFrameADDI.rrel3501
def relSum83_4 : Cert (base vs cs) := Cert.plusRel relSum83_3 (input 890) PerforatedGridProofFrameADDI.tr3432 PerforatedGridProofFrameADDI.rrel3508
def relSum83_5 : Cert (base vs cs) := Cert.plusRel relSum83_4 (input 892) PerforatedGridProofFrameADDI.tr3435 PerforatedGridProofFrameADDI.rrel3512
def g83 : Cert (base vs cs) := Cert.minRel 83 relSum83_5 PerforatedGridProofFrameADDI.tr3429 PerforatedGridProofFrameADDI.tr3434 PerforatedGridProofFrameADDI.tr3440 (by rfl) PerforatedGridProofFrameADDI.rrel3521
def relSum84_0 : Cert (base vs cs) := Cert.plusRel relZero (input 84) PerforatedGridProofFrameADDI.tr87 PerforatedGridProofFrameADDI.rrel3522
def relSum84_1 : Cert (base vs cs) := Cert.plusRel relSum84_0 (input 551) PerforatedGridProofFrameADDI.tr3441 PerforatedGridProofFrameADDI.rrel3526
def relSum84_2 : Cert (base vs cs) := Cert.plusRel relSum84_1 (input 552) PerforatedGridProofFrameADDI.tr3444 PerforatedGridProofFrameADDI.rrel3533
def relSum84_3 : Cert (base vs cs) := Cert.plusRel relSum84_2 (input 553) PerforatedGridProofFrameADDI.tr3449 PerforatedGridProofFrameADDI.rrel3544
def relSum84_4 : Cert (base vs cs) := Cert.plusRel relSum84_3 (input 940) PerforatedGridProofFrameADDI.tr3451 PerforatedGridProofFrameADDI.rrel3551
def relSum84_5 : Cert (base vs cs) := Cert.plusRel relSum84_4 (input 941) PerforatedGridProofFrameADDI.tr3454 PerforatedGridProofFrameADDI.rrel3555
def g84 : Cert (base vs cs) := Cert.minRel 84 relSum84_5 PerforatedGridProofFrameADDI.tr3448 PerforatedGridProofFrameADDI.tr3453 PerforatedGridProofFrameADDI.tr3459 (by rfl) PerforatedGridProofFrameADDI.rrel3563
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum85_0 : Cert (base vs cs) := Cert.plusRel relZero (input 85) PerforatedGridProofFrameADDI.tr88 PerforatedGridProofFrameADDI.rrel3564
def relSum85_1 : Cert (base vs cs) := Cert.plusRel relSum85_0 (input 722) PerforatedGridProofFrameADDI.tr3460 PerforatedGridProofFrameADDI.rrel3565
def relSum85_2 : Cert (base vs cs) := Cert.plusRel relSum85_1 (g26) PerforatedGridProofFrameADDI.tr3463 PerforatedGridProofFrameADDI.rrel3574
def relSum85_3 : Cert (base vs cs) := Cert.plusRel relSum85_2 (g36) PerforatedGridProofFrameADDI.tr3491 PerforatedGridProofFrameADDI.rrel3607
def g85 : Cert (base vs cs) := Cert.minRel 85 relSum85_3 PerforatedGridProofFrameADDI.tr3481 PerforatedGridProofFrameADDI.tr3490 PerforatedGridProofFrameADDI.tr3503 (by rfl) PerforatedGridProofFrameADDI.rrel3647
def relSum86_0 : Cert (base vs cs) := Cert.plusRel relZero (input 86) PerforatedGridProofFrameADDI.tr89 PerforatedGridProofFrameADDI.rrel3648
def relSum86_1 : Cert (base vs cs) := Cert.plusRel relSum86_0 (input 742) PerforatedGridProofFrameADDI.tr3504 PerforatedGridProofFrameADDI.rrel3649
def relSum86_2 : Cert (base vs cs) := Cert.plusRel relSum86_1 (input 744) PerforatedGridProofFrameADDI.tr3506 PerforatedGridProofFrameADDI.rrel3653
def relSum86_3 : Cert (base vs cs) := Cert.plusRel relSum86_2 (g85) PerforatedGridProofFrameADDI.tr3514 PerforatedGridProofFrameADDI.rrel3683
def g86 : Cert (base vs cs) := Cert.minRel 86 relSum86_3 PerforatedGridProofFrameADDI.tr3502 PerforatedGridProofFrameADDI.tr3513 PerforatedGridProofFrameADDI.tr3523 (by rfl) PerforatedGridProofFrameADDI.rrel3704
def relSum87_0 : Cert (base vs cs) := Cert.plusRel relZero (input 87) PerforatedGridProofFrameADDI.tr90 PerforatedGridProofFrameADDI.rrel3705
def relSum87_1 : Cert (base vs cs) := Cert.plusRel relSum87_0 (g86) PerforatedGridProofFrameADDI.tr3524 PerforatedGridProofFrameADDI.rrel3716
def g87 : Cert (base vs cs) := Cert.minRel 87 relSum87_1 PerforatedGridProofFrameADDI.tr3522 PerforatedGridProofFrameADDI.tr3464 PerforatedGridProofFrameADDI.tr3527 (by rfl) PerforatedGridProofFrameADDI.rrel3728
def relSum88_0 : Cert (base vs cs) := Cert.plusRel relZero (input 88) PerforatedGridProofFrameADDI.tr91 PerforatedGridProofFrameADDI.rrel3729
def relSum88_1 : Cert (base vs cs) := Cert.plusRel relSum88_0 (input 302) PerforatedGridProofFrameADDI.tr3528 PerforatedGridProofFrameADDI.rrel3732
def relSum88_2 : Cert (base vs cs) := Cert.plusRel relSum88_1 (input 303) PerforatedGridProofFrameADDI.tr3533 PerforatedGridProofFrameADDI.rrel3741
def relSum88_3 : Cert (base vs cs) := Cert.plusRel relSum88_2 (input 319) PerforatedGridProofFrameADDI.tr3541 PerforatedGridProofFrameADDI.rrel3762
def relSum88_4 : Cert (base vs cs) := Cert.plusRel relSum88_3 (input 561) PerforatedGridProofFrameADDI.tr3542 PerforatedGridProofFrameADDI.rrel3772
def relSum88_5 : Cert (base vs cs) := Cert.plusRel relSum88_4 (input 597) PerforatedGridProofFrameADDI.tr3545 PerforatedGridProofFrameADDI.rrel3776
def relSum88_6 : Cert (base vs cs) := Cert.plusRel relSum88_5 (input 598) PerforatedGridProofFrameADDI.tr3549 PerforatedGridProofFrameADDI.rrel3781
def relSum88_7 : Cert (base vs cs) := Cert.plusRel relSum88_6 (g28) PerforatedGridProofFrameADDI.tr3590 PerforatedGridProofFrameADDI.rrel3835
def g88 : Cert (base vs cs) := Cert.minRel 88 relSum88_7 PerforatedGridProofFrameADDI.tr3580 PerforatedGridProofFrameADDI.tr3589 PerforatedGridProofFrameADDI.tr3607 (by rfl) PerforatedGridProofFrameADDI.rrel3878
def relSum89_0 : Cert (base vs cs) := Cert.plusRel relZero (input 89) PerforatedGridProofFrameADDI.tr92 PerforatedGridProofFrameADDI.rrel3879
def relSum89_1 : Cert (base vs cs) := Cert.plusRel relSum89_0 (input 318) PerforatedGridProofFrameADDI.tr3608 PerforatedGridProofFrameADDI.rrel3882
def relSum89_2 : Cert (base vs cs) := Cert.plusRel relSum89_1 (input 342) PerforatedGridProofFrameADDI.tr3611 PerforatedGridProofFrameADDI.rrel3889
def relSum89_3 : Cert (base vs cs) := Cert.plusRel relSum89_2 (input 619) PerforatedGridProofFrameADDI.tr3612 PerforatedGridProofFrameADDI.rrel3893
def relSum89_4 : Cert (base vs cs) := Cert.plusRel relSum89_3 (input 621) PerforatedGridProofFrameADDI.tr3614 PerforatedGridProofFrameADDI.rrel3895
def relSum89_5 : Cert (base vs cs) := Cert.plusRel relSum89_4 (input 622) PerforatedGridProofFrameADDI.tr3618 PerforatedGridProofFrameADDI.rrel3900
def relSum89_6 : Cert (base vs cs) := Cert.plusRel relSum89_5 (g88) PerforatedGridProofFrameADDI.tr3676 PerforatedGridProofFrameADDI.rrel3992
def g89 : Cert (base vs cs) := Cert.minRel 89 relSum89_6 PerforatedGridProofFrameADDI.tr3663 PerforatedGridProofFrameADDI.tr3675 PerforatedGridProofFrameADDI.tr3713 (by rfl) PerforatedGridProofFrameADDI.rrel4039
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum90_0 : Cert (base vs cs) := Cert.plusRel relZero (input 90) PerforatedGridProofFrameADDI.tr93 PerforatedGridProofFrameADDI.rrel4040
def relSum90_1 : Cert (base vs cs) := Cert.plusRel relSum90_0 (input 314) PerforatedGridProofFrameADDI.tr3714 PerforatedGridProofFrameADDI.rrel4044
def relSum90_2 : Cert (base vs cs) := Cert.plusRel relSum90_1 (input 315) PerforatedGridProofFrameADDI.tr3719 PerforatedGridProofFrameADDI.rrel4052
def relSum90_3 : Cert (base vs cs) := Cert.plusRel relSum90_2 (input 338) PerforatedGridProofFrameADDI.tr3727 PerforatedGridProofFrameADDI.rrel4074
def relSum90_4 : Cert (base vs cs) := Cert.plusRel relSum90_3 (input 593) PerforatedGridProofFrameADDI.tr3728 PerforatedGridProofFrameADDI.rrel4084
def relSum90_5 : Cert (base vs cs) := Cert.plusRel relSum90_4 (input 615) PerforatedGridProofFrameADDI.tr3731 PerforatedGridProofFrameADDI.rrel4088
def relSum90_6 : Cert (base vs cs) := Cert.plusRel relSum90_5 (input 617) PerforatedGridProofFrameADDI.tr3735 PerforatedGridProofFrameADDI.rrel4093
def relSum90_7 : Cert (base vs cs) := Cert.plusRel relSum90_6 (g29) PerforatedGridProofFrameADDI.tr3774 PerforatedGridProofFrameADDI.rrel4141
def g90 : Cert (base vs cs) := Cert.minRel 90 relSum90_7 PerforatedGridProofFrameADDI.tr3764 PerforatedGridProofFrameADDI.tr3773 PerforatedGridProofFrameADDI.tr3791 (by rfl) PerforatedGridProofFrameADDI.rrel4180
def relSum91_0 : Cert (base vs cs) := Cert.plusRel relZero (input 91) PerforatedGridProofFrameADDI.tr94 PerforatedGridProofFrameADDI.rrel4181
def relSum91_1 : Cert (base vs cs) := Cert.plusRel relSum91_0 (input 339) PerforatedGridProofFrameADDI.tr3792 PerforatedGridProofFrameADDI.rrel4184
def relSum91_2 : Cert (base vs cs) := Cert.plusRel relSum91_1 (input 348) PerforatedGridProofFrameADDI.tr3795 PerforatedGridProofFrameADDI.rrel4192
def relSum91_3 : Cert (base vs cs) := Cert.plusRel relSum91_2 (input 646) PerforatedGridProofFrameADDI.tr3796 PerforatedGridProofFrameADDI.rrel4196
def relSum91_4 : Cert (base vs cs) := Cert.plusRel relSum91_3 (input 648) PerforatedGridProofFrameADDI.tr3798 PerforatedGridProofFrameADDI.rrel4199
def relSum91_5 : Cert (base vs cs) := Cert.plusRel relSum91_4 (input 649) PerforatedGridProofFrameADDI.tr3802 PerforatedGridProofFrameADDI.rrel4204
def relSum91_6 : Cert (base vs cs) := Cert.plusRel relSum91_5 (g90) PerforatedGridProofFrameADDI.tr3858 PerforatedGridProofFrameADDI.rrel4289
def g91 : Cert (base vs cs) := Cert.minRel 91 relSum91_6 PerforatedGridProofFrameADDI.tr3845 PerforatedGridProofFrameADDI.tr3857 PerforatedGridProofFrameADDI.tr3892 (by rfl) PerforatedGridProofFrameADDI.rrel4335
def relSum92_0 : Cert (base vs cs) := Cert.plusRel relZero (input 92) PerforatedGridProofFrameADDI.tr95 PerforatedGridProofFrameADDI.rrel4336
def relSum92_1 : Cert (base vs cs) := Cert.plusRel relSum92_0 (input 389) PerforatedGridProofFrameADDI.tr3893 PerforatedGridProofFrameADDI.rrel4340
def relSum92_2 : Cert (base vs cs) := Cert.plusRel relSum92_1 (input 401) PerforatedGridProofFrameADDI.tr3898 PerforatedGridProofFrameADDI.rrel4350
def relSum92_3 : Cert (base vs cs) := Cert.plusRel relSum92_2 (input 402) PerforatedGridProofFrameADDI.tr3907 PerforatedGridProofFrameADDI.rrel4369
def relSum92_4 : Cert (base vs cs) := Cert.plusRel relSum92_3 (input 716) PerforatedGridProofFrameADDI.tr3909 PerforatedGridProofFrameADDI.rrel4381
def relSum92_5 : Cert (base vs cs) := Cert.plusRel relSum92_4 (input 732) PerforatedGridProofFrameADDI.tr3911 PerforatedGridProofFrameADDI.rrel4385
def relSum92_6 : Cert (base vs cs) := Cert.plusRel relSum92_5 (input 734) PerforatedGridProofFrameADDI.tr3915 PerforatedGridProofFrameADDI.rrel4390
def relSum92_7 : Cert (base vs cs) := Cert.plusRel relSum92_6 (g30) PerforatedGridProofFrameADDI.tr3963 PerforatedGridProofFrameADDI.rrel4446
def g92 : Cert (base vs cs) := Cert.minRel 92 relSum92_7 PerforatedGridProofFrameADDI.tr3953 PerforatedGridProofFrameADDI.tr3962 PerforatedGridProofFrameADDI.tr4001 (by rfl) PerforatedGridProofFrameADDI.rrel4494
def relSum93_0 : Cert (base vs cs) := Cert.plusRel relZero (input 93) PerforatedGridProofFrameADDI.tr96 PerforatedGridProofFrameADDI.rrel4495
def relSum93_1 : Cert (base vs cs) := Cert.plusRel relSum93_0 (input 418) PerforatedGridProofFrameADDI.tr4002 PerforatedGridProofFrameADDI.rrel4498
def relSum93_2 : Cert (base vs cs) := Cert.plusRel relSum93_1 (input 419) PerforatedGridProofFrameADDI.tr4007 PerforatedGridProofFrameADDI.rrel4504
def relSum93_3 : Cert (base vs cs) := Cert.plusRel relSum93_2 (input 736) PerforatedGridProofFrameADDI.tr4008 PerforatedGridProofFrameADDI.rrel4510
def relSum93_4 : Cert (base vs cs) := Cert.plusRel relSum93_3 (input 758) PerforatedGridProofFrameADDI.tr4010 PerforatedGridProofFrameADDI.rrel4514
def relSum93_5 : Cert (base vs cs) := Cert.plusRel relSum93_4 (input 759) PerforatedGridProofFrameADDI.tr4013 PerforatedGridProofFrameADDI.rrel4518
def relSum93_6 : Cert (base vs cs) := Cert.plusRel relSum93_5 (g92) PerforatedGridProofFrameADDI.tr4036 PerforatedGridProofFrameADDI.rrel4651
def g93 : Cert (base vs cs) := Cert.minRel 93 relSum93_6 PerforatedGridProofFrameADDI.tr4027 PerforatedGridProofFrameADDI.tr4035 PerforatedGridProofFrameADDI.tr4053 (by rfl) PerforatedGridProofFrameADDI.rrel4716
def relSum94_0 : Cert (base vs cs) := Cert.plusRel relZero (input 94) PerforatedGridProofFrameADDI.tr97 PerforatedGridProofFrameADDI.rrel4717
def relSum94_1 : Cert (base vs cs) := Cert.plusRel relSum94_0 (input 420) PerforatedGridProofFrameADDI.tr4054 PerforatedGridProofFrameADDI.rrel4721
def relSum94_2 : Cert (base vs cs) := Cert.plusRel relSum94_1 (input 421) PerforatedGridProofFrameADDI.tr4058 PerforatedGridProofFrameADDI.rrel4729
def relSum94_3 : Cert (base vs cs) := Cert.plusRel relSum94_2 (input 436) PerforatedGridProofFrameADDI.tr4063 PerforatedGridProofFrameADDI.rrel4743
def relSum94_4 : Cert (base vs cs) := Cert.plusRel relSum94_3 (input 743) PerforatedGridProofFrameADDI.tr4064 PerforatedGridProofFrameADDI.rrel4749
def relSum94_5 : Cert (base vs cs) := Cert.plusRel relSum94_4 (input 761) PerforatedGridProofFrameADDI.tr4067 PerforatedGridProofFrameADDI.rrel4753
def relSum94_6 : Cert (base vs cs) := Cert.plusRel relSum94_5 (input 763) PerforatedGridProofFrameADDI.tr4069 PerforatedGridProofFrameADDI.rrel4759
def relSum94_7 : Cert (base vs cs) := Cert.plusRel relSum94_6 (g87) PerforatedGridProofFrameADDI.tr4110 PerforatedGridProofFrameADDI.rrel4820
def g94 : Cert (base vs cs) := Cert.minRel 94 relSum94_7 PerforatedGridProofFrameADDI.tr4102 PerforatedGridProofFrameADDI.tr4109 PerforatedGridProofFrameADDI.tr4139 (by rfl) PerforatedGridProofFrameADDI.rrel4869
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum95_0 : Cert (base vs cs) := Cert.plusRel relZero (input 95) PerforatedGridProofFrameADDI.tr98 PerforatedGridProofFrameADDI.rrel4870
def relSum95_1 : Cert (base vs cs) := Cert.plusRel relSum95_0 (input 437) PerforatedGridProofFrameADDI.tr4140 PerforatedGridProofFrameADDI.rrel4874
def relSum95_2 : Cert (base vs cs) := Cert.plusRel relSum95_1 (input 452) PerforatedGridProofFrameADDI.tr4145 PerforatedGridProofFrameADDI.rrel4885
def relSum95_3 : Cert (base vs cs) := Cert.plusRel relSum95_2 (input 784) PerforatedGridProofFrameADDI.tr4147 PerforatedGridProofFrameADDI.rrel4892
def relSum95_4 : Cert (base vs cs) := Cert.plusRel relSum95_3 (input 786) PerforatedGridProofFrameADDI.tr4149 PerforatedGridProofFrameADDI.rrel4896
def relSum95_5 : Cert (base vs cs) := Cert.plusRel relSum95_4 (input 787) PerforatedGridProofFrameADDI.tr4152 PerforatedGridProofFrameADDI.rrel4900
def relSum95_6 : Cert (base vs cs) := Cert.plusRel relSum95_5 (g94) PerforatedGridProofFrameADDI.tr4179 PerforatedGridProofFrameADDI.rrel5004
def g95 : Cert (base vs cs) := Cert.minRel 95 relSum95_6 PerforatedGridProofFrameADDI.tr4169 PerforatedGridProofFrameADDI.tr4178 PerforatedGridProofFrameADDI.tr4184 (by rfl) PerforatedGridProofFrameADDI.rrel5051
def relSum96_0 : Cert (base vs cs) := Cert.plusRel relZero (input 96) PerforatedGridProofFrameADDI.tr99 PerforatedGridProofFrameADDI.rrel5052
def relSum96_1 : Cert (base vs cs) := Cert.plusRel relSum96_0 (input 451) PerforatedGridProofFrameADDI.tr4185 PerforatedGridProofFrameADDI.rrel5056
def relSum96_2 : Cert (base vs cs) := Cert.plusRel relSum96_1 (input 460) PerforatedGridProofFrameADDI.tr4190 PerforatedGridProofFrameADDI.rrel5066
def relSum96_3 : Cert (base vs cs) := Cert.plusRel relSum96_2 (input 461) PerforatedGridProofFrameADDI.tr4198 PerforatedGridProofFrameADDI.rrel5078
def relSum96_4 : Cert (base vs cs) := Cert.plusRel relSum96_3 (input 807) PerforatedGridProofFrameADDI.tr4200 PerforatedGridProofFrameADDI.rrel5089
def relSum96_5 : Cert (base vs cs) := Cert.plusRel relSum96_4 (input 817) PerforatedGridProofFrameADDI.tr4203 PerforatedGridProofFrameADDI.rrel5093
def relSum96_6 : Cert (base vs cs) := Cert.plusRel relSum96_5 (input 819) PerforatedGridProofFrameADDI.tr4206 PerforatedGridProofFrameADDI.rrel5097
def relSum96_7 : Cert (base vs cs) := Cert.plusRel relSum96_6 (g32) PerforatedGridProofFrameADDI.tr4251 PerforatedGridProofFrameADDI.rrel5158
def g96 : Cert (base vs cs) := Cert.minRel 96 relSum96_7 PerforatedGridProofFrameADDI.tr4242 PerforatedGridProofFrameADDI.tr4250 PerforatedGridProofFrameADDI.tr4284 (by rfl) PerforatedGridProofFrameADDI.rrel5204
def relSum97_0 : Cert (base vs cs) := Cert.plusRel relZero (input 97) PerforatedGridProofFrameADDI.tr100 PerforatedGridProofFrameADDI.rrel5205
def relSum97_1 : Cert (base vs cs) := Cert.plusRel relSum97_0 (input 434) PerforatedGridProofFrameADDI.tr4285 PerforatedGridProofFrameADDI.rrel5208
def relSum97_2 : Cert (base vs cs) := Cert.plusRel relSum97_1 (input 449) PerforatedGridProofFrameADDI.tr4290 PerforatedGridProofFrameADDI.rrel5217
def relSum97_3 : Cert (base vs cs) := Cert.plusRel relSum97_2 (input 450) PerforatedGridProofFrameADDI.tr4295 PerforatedGridProofFrameADDI.rrel5227
def relSum97_4 : Cert (base vs cs) := Cert.plusRel relSum97_3 (input 781) PerforatedGridProofFrameADDI.tr4297 PerforatedGridProofFrameADDI.rrel5234
def relSum97_5 : Cert (base vs cs) := Cert.plusRel relSum97_4 (input 801) PerforatedGridProofFrameADDI.tr4299 PerforatedGridProofFrameADDI.rrel5237
def relSum97_6 : Cert (base vs cs) := Cert.plusRel relSum97_5 (input 803) PerforatedGridProofFrameADDI.tr4301 PerforatedGridProofFrameADDI.rrel5243
def relSum97_7 : Cert (base vs cs) := Cert.plusRel relSum97_6 (g31) PerforatedGridProofFrameADDI.tr4340 PerforatedGridProofFrameADDI.rrel5309
def g97 : Cert (base vs cs) := Cert.minRel 97 relSum97_7 PerforatedGridProofFrameADDI.tr4331 PerforatedGridProofFrameADDI.tr4339 PerforatedGridProofFrameADDI.tr4362 (by rfl) PerforatedGridProofFrameADDI.rrel5354
def relSum98_0 : Cert (base vs cs) := Cert.plusRel relZero (input 98) PerforatedGridProofFrameADDI.tr101 PerforatedGridProofFrameADDI.rrel5355
def relSum98_1 : Cert (base vs cs) := Cert.plusRel relSum98_0 (input 789) PerforatedGridProofFrameADDI.tr4363 PerforatedGridProofFrameADDI.rrel5356
def relSum98_2 : Cert (base vs cs) := Cert.plusRel relSum98_1 (g95) PerforatedGridProofFrameADDI.tr4384 PerforatedGridProofFrameADDI.rrel5401
def relSum98_3 : Cert (base vs cs) := Cert.plusRel relSum98_2 (g96) PerforatedGridProofFrameADDI.tr4634 PerforatedGridProofFrameADDI.rrel5715
def g98 : Cert (base vs cs) := Cert.minRel 98 relSum98_3 PerforatedGridProofFrameADDI.tr4560 PerforatedGridProofFrameADDI.tr4633 PerforatedGridProofFrameADDI.tr4659 (by rfl) PerforatedGridProofFrameADDI.rrel5991
def relSum99_0 : Cert (base vs cs) := Cert.plusRel relZero (input 99) PerforatedGridProofFrameADDI.tr102 PerforatedGridProofFrameADDI.rrel5992
def relSum99_1 : Cert (base vs cs) := Cert.plusRel relSum99_0 (input 806) PerforatedGridProofFrameADDI.tr4660 PerforatedGridProofFrameADDI.rrel5993
def relSum99_2 : Cert (base vs cs) := Cert.plusRel relSum99_1 (input 808) PerforatedGridProofFrameADDI.tr4662 PerforatedGridProofFrameADDI.rrel5997
def relSum99_3 : Cert (base vs cs) := Cert.plusRel relSum99_2 (g98) PerforatedGridProofFrameADDI.tr4707 PerforatedGridProofFrameADDI.rrel6248
def g99 : Cert (base vs cs) := Cert.minRel 99 relSum99_3 PerforatedGridProofFrameADDI.tr4658 PerforatedGridProofFrameADDI.tr4706 PerforatedGridProofFrameADDI.tr4739 (by rfl) PerforatedGridProofFrameADDI.rrel6364
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum100_0 : Cert (base vs cs) := Cert.plusRel relZero (input 100) PerforatedGridProofFrameADDI.tr103 PerforatedGridProofFrameADDI.rrel6365
def relSum100_1 : Cert (base vs cs) := Cert.plusRel relSum100_0 (g99) PerforatedGridProofFrameADDI.tr4778 PerforatedGridProofFrameADDI.rrel6475
def g100 : Cert (base vs cs) := Cert.minRel 100 relSum100_1 PerforatedGridProofFrameADDI.tr4738 PerforatedGridProofFrameADDI.tr4777 PerforatedGridProofFrameADDI.tr4792 (by rfl) PerforatedGridProofFrameADDI.rrel6571
def relSum101_0 : Cert (base vs cs) := Cert.plusRel relZero (input 101) PerforatedGridProofFrameADDI.tr104 PerforatedGridProofFrameADDI.rrel6572
def relSum101_1 : Cert (base vs cs) := Cert.plusRel relSum101_0 (input 435) PerforatedGridProofFrameADDI.tr4793 PerforatedGridProofFrameADDI.rrel6576
def relSum101_2 : Cert (base vs cs) := Cert.plusRel relSum101_1 (input 782) PerforatedGridProofFrameADDI.tr4795 PerforatedGridProofFrameADDI.rrel6579
def relSum101_3 : Cert (base vs cs) := Cert.plusRel relSum101_2 (input 785) PerforatedGridProofFrameADDI.tr4797 PerforatedGridProofFrameADDI.rrel6582
def relSum101_4 : Cert (base vs cs) := Cert.plusRel relSum101_3 (g100) PerforatedGridProofFrameADDI.tr4830 PerforatedGridProofFrameADDI.rrel6675
def g101 : Cert (base vs cs) := Cert.minRel 101 relSum101_4 PerforatedGridProofFrameADDI.tr4819 PerforatedGridProofFrameADDI.tr4829 PerforatedGridProofFrameADDI.tr4847 (by rfl) PerforatedGridProofFrameADDI.rrel6746
def relSum102_0 : Cert (base vs cs) := Cert.plusRel relZero (input 102) PerforatedGridProofFrameADDI.tr105 PerforatedGridProofFrameADDI.rrel6747
def relSum102_1 : Cert (base vs cs) := Cert.plusRel relSum102_0 (input 762) PerforatedGridProofFrameADDI.tr4848 PerforatedGridProofFrameADDI.rrel6748
def relSum102_2 : Cert (base vs cs) := Cert.plusRel relSum102_1 (input 780) PerforatedGridProofFrameADDI.tr4850 PerforatedGridProofFrameADDI.rrel6752
def relSum102_3 : Cert (base vs cs) := Cert.plusRel relSum102_2 (input 783) PerforatedGridProofFrameADDI.tr4852 PerforatedGridProofFrameADDI.rrel6756
def relSum102_4 : Cert (base vs cs) := Cert.plusRel relSum102_3 (g97) PerforatedGridProofFrameADDI.tr4864 PerforatedGridProofFrameADDI.rrel6801
def relSum102_5 : Cert (base vs cs) := Cert.plusRel relSum102_4 (g101) PerforatedGridProofFrameADDI.tr5037 PerforatedGridProofFrameADDI.rrel7083
def g102 : Cert (base vs cs) := Cert.minRel 102 relSum102_5 PerforatedGridProofFrameADDI.tr5007 PerforatedGridProofFrameADDI.tr5036 PerforatedGridProofFrameADDI.tr5107 (by rfl) PerforatedGridProofFrameADDI.rrel7294
def relSum103_0 : Cert (base vs cs) := Cert.plusRel relZero (input 103) PerforatedGridProofFrameADDI.tr106 PerforatedGridProofFrameADDI.rrel7295
def relSum103_1 : Cert (base vs cs) := Cert.plusRel relSum103_0 (input 804) PerforatedGridProofFrameADDI.tr5108 PerforatedGridProofFrameADDI.rrel7296
def relSum103_2 : Cert (base vs cs) := Cert.plusRel relSum103_1 (input 805) PerforatedGridProofFrameADDI.tr5109 PerforatedGridProofFrameADDI.rrel7297
def relSum103_3 : Cert (base vs cs) := Cert.plusRel relSum103_2 (g102) PerforatedGridProofFrameADDI.tr5133 PerforatedGridProofFrameADDI.rrel7534
def g103 : Cert (base vs cs) := Cert.minRel 103 relSum103_3 PerforatedGridProofFrameADDI.tr5106 PerforatedGridProofFrameADDI.tr5132 PerforatedGridProofFrameADDI.tr5162 (by rfl) PerforatedGridProofFrameADDI.rrel7652
def relSum104_0 : Cert (base vs cs) := Cert.plusRel relZero (input 104) PerforatedGridProofFrameADDI.tr107 PerforatedGridProofFrameADDI.rrel7653
def relSum104_1 : Cert (base vs cs) := Cert.plusRel relSum104_0 (g103) PerforatedGridProofFrameADDI.tr5181 PerforatedGridProofFrameADDI.rrel7743
def g104 : Cert (base vs cs) := Cert.minRel 104 relSum104_1 PerforatedGridProofFrameADDI.tr5161 PerforatedGridProofFrameADDI.tr5180 PerforatedGridProofFrameADDI.tr5199 (by rfl) PerforatedGridProofFrameADDI.rrel7876
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum105_0 : Cert (base vs cs) := Cert.plusRel relZero (input 105) PerforatedGridProofFrameADDI.tr108 PerforatedGridProofFrameADDI.rrel7877
def relSum105_1 : Cert (base vs cs) := Cert.plusRel relSum105_0 (input 818) PerforatedGridProofFrameADDI.tr5200 PerforatedGridProofFrameADDI.rrel7878
def relSum105_2 : Cert (base vs cs) := Cert.plusRel relSum105_1 (g104) PerforatedGridProofFrameADDI.tr5228 PerforatedGridProofFrameADDI.rrel7932
def g105 : Cert (base vs cs) := Cert.minRel 105 relSum105_2 PerforatedGridProofFrameADDI.tr5189 PerforatedGridProofFrameADDI.tr5227 PerforatedGridProofFrameADDI.tr5248 (by rfl) PerforatedGridProofFrameADDI.rrel8003
def relSum106_0 : Cert (base vs cs) := Cert.plusRel relZero (input 106) PerforatedGridProofFrameADDI.tr109 PerforatedGridProofFrameADDI.rrel8004
def relSum106_1 : Cert (base vs cs) := Cert.plusRel relSum106_0 (input 830) PerforatedGridProofFrameADDI.tr5249 PerforatedGridProofFrameADDI.rrel8005
def relSum106_2 : Cert (base vs cs) := Cert.plusRel relSum106_1 (g105) PerforatedGridProofFrameADDI.tr5252 PerforatedGridProofFrameADDI.rrel8049
def g106 : Cert (base vs cs) := Cert.minRel 106 relSum106_2 PerforatedGridProofFrameADDI.tr5247 PerforatedGridProofFrameADDI.tr5251 PerforatedGridProofFrameADDI.tr5254 (by rfl) PerforatedGridProofFrameADDI.rrel8094
def relSum107_0 : Cert (base vs cs) := Cert.plusRel relZero (input 107) PerforatedGridProofFrameADDI.tr110 PerforatedGridProofFrameADDI.rrel8095
def relSum107_1 : Cert (base vs cs) := Cert.plusRel relSum107_0 (g106) PerforatedGridProofFrameADDI.tr5272 PerforatedGridProofFrameADDI.rrel8122
def g107 : Cert (base vs cs) := Cert.minRel 107 relSum107_1 PerforatedGridProofFrameADDI.tr5253 PerforatedGridProofFrameADDI.tr5271 PerforatedGridProofFrameADDI.tr5278 (by rfl) PerforatedGridProofFrameADDI.rrel8150
def relSum108_0 : Cert (base vs cs) := Cert.plusRel relZero (input 108) PerforatedGridProofFrameADDI.tr111 PerforatedGridProofFrameADDI.rrel8151
def relSum108_1 : Cert (base vs cs) := Cert.plusRel relSum108_0 (input 433) PerforatedGridProofFrameADDI.tr5279 PerforatedGridProofFrameADDI.rrel8154
def relSum108_2 : Cert (base vs cs) := Cert.plusRel relSum108_1 (input 778) PerforatedGridProofFrameADDI.tr5281 PerforatedGridProofFrameADDI.rrel8157
def relSum108_3 : Cert (base vs cs) := Cert.plusRel relSum108_2 (g107) PerforatedGridProofFrameADDI.tr5306 PerforatedGridProofFrameADDI.rrel8198
def g108 : Cert (base vs cs) := Cert.minRel 108 relSum108_3 PerforatedGridProofFrameADDI.tr5298 PerforatedGridProofFrameADDI.tr5305 PerforatedGridProofFrameADDI.tr5313 (by rfl) PerforatedGridProofFrameADDI.rrel8233
def relSum109_0 : Cert (base vs cs) := Cert.plusRel relZero (input 109) PerforatedGridProofFrameADDI.tr112 PerforatedGridProofFrameADDI.rrel8234
def relSum109_1 : Cert (base vs cs) := Cert.plusRel relSum109_0 (input 779) PerforatedGridProofFrameADDI.tr5314 PerforatedGridProofFrameADDI.rrel8235
def relSum109_2 : Cert (base vs cs) := Cert.plusRel relSum109_1 (g108) PerforatedGridProofFrameADDI.tr5320 PerforatedGridProofFrameADDI.rrel8253
def g109 : Cert (base vs cs) := Cert.minRel 109 relSum109_2 PerforatedGridProofFrameADDI.tr5310 PerforatedGridProofFrameADDI.tr5319 PerforatedGridProofFrameADDI.tr5322 (by rfl) PerforatedGridProofFrameADDI.rrel8263
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum110_0 : Cert (base vs cs) := Cert.plusRel relZero (input 110) PerforatedGridProofFrameADDI.tr113 PerforatedGridProofFrameADDI.rrel8264
def relSum110_1 : Cert (base vs cs) := Cert.plusRel relSum110_0 (input 740) PerforatedGridProofFrameADDI.tr5323 PerforatedGridProofFrameADDI.rrel8265
def relSum110_2 : Cert (base vs cs) := Cert.plusRel relSum110_1 (input 741) PerforatedGridProofFrameADDI.tr5324 PerforatedGridProofFrameADDI.rrel8266
def relSum110_3 : Cert (base vs cs) := Cert.plusRel relSum110_2 (g60) PerforatedGridProofFrameADDI.tr5329 PerforatedGridProofFrameADDI.rrel8277
def relSum110_4 : Cert (base vs cs) := Cert.plusRel relSum110_3 (g109) PerforatedGridProofFrameADDI.tr5342 PerforatedGridProofFrameADDI.rrel8293
def g110 : Cert (base vs cs) := Cert.minRel 110 relSum110_4 PerforatedGridProofFrameADDI.tr5336 PerforatedGridProofFrameADDI.tr5341 PerforatedGridProofFrameADDI.tr5344 (by rfl) PerforatedGridProofFrameADDI.rrel8303
def relSum111_0 : Cert (base vs cs) := Cert.plusRel relZero (input 111) PerforatedGridProofFrameADDI.tr114 PerforatedGridProofFrameADDI.rrel8304
def relSum111_1 : Cert (base vs cs) := Cert.plusRel relSum111_0 (g110) PerforatedGridProofFrameADDI.tr5347 PerforatedGridProofFrameADDI.rrel8310
def g111 : Cert (base vs cs) := Cert.minRel 111 relSum111_1 PerforatedGridProofFrameADDI.tr5343 PerforatedGridProofFrameADDI.tr5346 PerforatedGridProofFrameADDI.tr5343 (by rfl) PerforatedGridProofFrameADDI.rrel8314
def relSum112_0 : Cert (base vs cs) := Cert.plusRel relZero (input 112) PerforatedGridProofFrameADDI.tr115 PerforatedGridProofFrameADDI.rrel8315
def relSum112_1 : Cert (base vs cs) := Cert.plusRel relSum112_0 (g111) PerforatedGridProofFrameADDI.tr5349 PerforatedGridProofFrameADDI.rrel8319
def g112 : Cert (base vs cs) := Cert.minRel 112 relSum112_1 PerforatedGridProofFrameADDI.tr4865 PerforatedGridProofFrameADDI.tr5348 PerforatedGridProofFrameADDI.tr5350 (by rfl) PerforatedGridProofFrameADDI.rrel8320
def relSum113_0 : Cert (base vs cs) := Cert.plusRel relZero (input 113) PerforatedGridProofFrameADDI.tr116 PerforatedGridProofFrameADDI.rrel8321
def relSum113_1 : Cert (base vs cs) := Cert.plusRel relSum113_0 (input 735) PerforatedGridProofFrameADDI.tr5351 PerforatedGridProofFrameADDI.rrel8322
def relSum113_2 : Cert (base vs cs) := Cert.plusRel relSum113_1 (input 738) PerforatedGridProofFrameADDI.tr5352 PerforatedGridProofFrameADDI.rrel8323
def relSum113_3 : Cert (base vs cs) := Cert.plusRel relSum113_2 (g93) PerforatedGridProofFrameADDI.tr5364 PerforatedGridProofFrameADDI.rrel8371
def relSum113_4 : Cert (base vs cs) := Cert.plusRel relSum113_3 (g112) PerforatedGridProofFrameADDI.tr5434 PerforatedGridProofFrameADDI.rrel8455
def g113 : Cert (base vs cs) := Cert.minRel 113 relSum113_4 PerforatedGridProofFrameADDI.tr5412 PerforatedGridProofFrameADDI.tr5433 PerforatedGridProofFrameADDI.tr5443 (by rfl) PerforatedGridProofFrameADDI.rrel8531
def relSum114_0 : Cert (base vs cs) := Cert.plusRel relZero (input 114) PerforatedGridProofFrameADDI.tr117 PerforatedGridProofFrameADDI.rrel8532
def relSum114_1 : Cert (base vs cs) := Cert.plusRel relSum114_0 (input 760) PerforatedGridProofFrameADDI.tr5444 PerforatedGridProofFrameADDI.rrel8533
def relSum114_2 : Cert (base vs cs) := Cert.plusRel relSum114_1 (g113) PerforatedGridProofFrameADDI.tr5462 PerforatedGridProofFrameADDI.rrel8616
def g114 : Cert (base vs cs) := Cert.minRel 114 relSum114_2 PerforatedGridProofFrameADDI.tr5442 PerforatedGridProofFrameADDI.tr5461 PerforatedGridProofFrameADDI.tr5478 (by rfl) PerforatedGridProofFrameADDI.rrel8664
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum115_0 : Cert (base vs cs) := Cert.plusRel relZero (input 115) PerforatedGridProofFrameADDI.tr118 PerforatedGridProofFrameADDI.rrel8665
def relSum115_1 : Cert (base vs cs) := Cert.plusRel relSum115_0 (input 777) PerforatedGridProofFrameADDI.tr5479 PerforatedGridProofFrameADDI.rrel8666
def relSum115_2 : Cert (base vs cs) := Cert.plusRel relSum115_1 (g114) PerforatedGridProofFrameADDI.tr5488 PerforatedGridProofFrameADDI.rrel8691
def g115 : Cert (base vs cs) := Cert.minRel 115 relSum115_2 PerforatedGridProofFrameADDI.tr5471 PerforatedGridProofFrameADDI.tr5487 PerforatedGridProofFrameADDI.tr5471 (by rfl) PerforatedGridProofFrameADDI.rrel8702
def relSum116_0 : Cert (base vs cs) := Cert.plusRel relZero (input 116) PerforatedGridProofFrameADDI.tr119 PerforatedGridProofFrameADDI.rrel8703
def relSum116_1 : Cert (base vs cs) := Cert.plusRel relSum116_0 (g115) PerforatedGridProofFrameADDI.tr5497 PerforatedGridProofFrameADDI.rrel8713
def g116 : Cert (base vs cs) := Cert.minRel 116 relSum116_1 PerforatedGridProofFrameADDI.tr5470 PerforatedGridProofFrameADDI.tr5496 PerforatedGridProofFrameADDI.tr5498 (by rfl) PerforatedGridProofFrameADDI.rrel8724
def relSum117_0 : Cert (base vs cs) := Cert.plusRel relZero (input 117) PerforatedGridProofFrameADDI.tr120 PerforatedGridProofFrameADDI.rrel8725
def relSum117_1 : Cert (base vs cs) := Cert.plusRel relSum117_0 (input 713) PerforatedGridProofFrameADDI.tr5499 PerforatedGridProofFrameADDI.rrel8726
def relSum117_2 : Cert (base vs cs) := Cert.plusRel relSum117_1 (input 714) PerforatedGridProofFrameADDI.tr5500 PerforatedGridProofFrameADDI.rrel8727
def relSum117_3 : Cert (base vs cs) := Cert.plusRel relSum117_2 (g56) PerforatedGridProofFrameADDI.tr5506 PerforatedGridProofFrameADDI.rrel8740
def relSum117_4 : Cert (base vs cs) := Cert.plusRel relSum117_3 (g116) PerforatedGridProofFrameADDI.tr5525 PerforatedGridProofFrameADDI.rrel8766
def g117 : Cert (base vs cs) := Cert.minRel 117 relSum117_4 PerforatedGridProofFrameADDI.tr5515 PerforatedGridProofFrameADDI.tr5524 PerforatedGridProofFrameADDI.tr5532 (by rfl) PerforatedGridProofFrameADDI.rrel8790
def relSum118_0 : Cert (base vs cs) := Cert.plusRel relZero (input 118) PerforatedGridProofFrameADDI.tr121 PerforatedGridProofFrameADDI.rrel8791
def relSum118_1 : Cert (base vs cs) := Cert.plusRel relSum118_0 (g117) PerforatedGridProofFrameADDI.tr5535 PerforatedGridProofFrameADDI.rrel8806
def g118 : Cert (base vs cs) := Cert.minRel 118 relSum118_1 PerforatedGridProofFrameADDI.tr5531 PerforatedGridProofFrameADDI.tr5534 PerforatedGridProofFrameADDI.tr5538 (by rfl) PerforatedGridProofFrameADDI.rrel8816
def relSum119_0 : Cert (base vs cs) := Cert.plusRel relZero (input 119) PerforatedGridProofFrameADDI.tr122 PerforatedGridProofFrameADDI.rrel8817
def relSum119_1 : Cert (base vs cs) := Cert.plusRel relSum119_0 (input 715) PerforatedGridProofFrameADDI.tr5540 PerforatedGridProofFrameADDI.rrel8819
def relSum119_2 : Cert (base vs cs) := Cert.plusRel relSum119_1 (g57) PerforatedGridProofFrameADDI.tr5543 PerforatedGridProofFrameADDI.rrel8829
def relSum119_3 : Cert (base vs cs) := Cert.plusRel relSum119_2 (g118) PerforatedGridProofFrameADDI.tr5566 PerforatedGridProofFrameADDI.rrel8861
def g119 : Cert (base vs cs) := Cert.minRel 119 relSum119_3 PerforatedGridProofFrameADDI.tr5560 PerforatedGridProofFrameADDI.tr5565 PerforatedGridProofFrameADDI.tr5572 (by rfl) PerforatedGridProofFrameADDI.rrel8891
end PerforatedGridProofFrameADDR

end
