import FrameRelaxedBatch1
namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum80_0 : Cert (base vs cs) := Cert.plusRel relZero (input 80) M11FrameADDI.tr83 M11FrameADDI.rrel3357
def relSum80_1 : Cert (base vs cs) := Cert.plusRel relSum80_0 (input 545) M11FrameADDI.tr3365 M11FrameADDI.rrel3359
def relSum80_2 : Cert (base vs cs) := Cert.plusRel relSum80_1 (input 546) M11FrameADDI.tr3368 M11FrameADDI.rrel3366
def relSum80_3 : Cert (base vs cs) := Cert.plusRel relSum80_2 (input 547) M11FrameADDI.tr3374 M11FrameADDI.rrel3381
def relSum80_4 : Cert (base vs cs) := Cert.plusRel relSum80_3 (input 934) M11FrameADDI.tr3376 M11FrameADDI.rrel3390
def relSum80_5 : Cert (base vs cs) := Cert.plusRel relSum80_4 (input 935) M11FrameADDI.tr3379 M11FrameADDI.rrel3394
def g80 : Cert (base vs cs) := Cert.minRel 80 relSum80_5 M11FrameADDI.tr3373 M11FrameADDI.tr3378 M11FrameADDI.tr3389 (by rfl) M11FrameADDI.rrel3407
def relSum81_0 : Cert (base vs cs) := Cert.plusRel relZero (input 81) M11FrameADDI.tr84 M11FrameADDI.rrel3408
def relSum81_1 : Cert (base vs cs) := Cert.plusRel relSum81_0 (input 508) M11FrameADDI.tr3390 M11FrameADDI.rrel3412
def relSum81_2 : Cert (base vs cs) := Cert.plusRel relSum81_1 (input 509) M11FrameADDI.tr3392 M11FrameADDI.rrel3418
def relSum81_3 : Cert (base vs cs) := Cert.plusRel relSum81_2 (input 510) M11FrameADDI.tr3396 M11FrameADDI.rrel3424
def relSum81_4 : Cert (base vs cs) := Cert.plusRel relSum81_3 (input 885) M11FrameADDI.tr3398 M11FrameADDI.rrel3430
def relSum81_5 : Cert (base vs cs) := Cert.plusRel relSum81_4 (input 887) M11FrameADDI.tr3400 M11FrameADDI.rrel3434
def g81 : Cert (base vs cs) := Cert.minRel 81 relSum81_5 M11FrameADDI.tr3395 M11FrameADDI.tr3399 M11FrameADDI.tr3405 (by rfl) M11FrameADDI.rrel3443
def relSum82_0 : Cert (base vs cs) := Cert.plusRel relZero (input 82) M11FrameADDI.tr85 M11FrameADDI.rrel3444
def relSum82_1 : Cert (base vs cs) := Cert.plusRel relSum82_0 (input 548) M11FrameADDI.tr3406 M11FrameADDI.rrel3446
def relSum82_2 : Cert (base vs cs) := Cert.plusRel relSum82_1 (input 549) M11FrameADDI.tr3408 M11FrameADDI.rrel3452
def relSum82_3 : Cert (base vs cs) := Cert.plusRel relSum82_2 (input 550) M11FrameADDI.tr3412 M11FrameADDI.rrel3458
def relSum82_4 : Cert (base vs cs) := Cert.plusRel relSum82_3 (input 937) M11FrameADDI.tr3414 M11FrameADDI.rrel3464
def relSum82_5 : Cert (base vs cs) := Cert.plusRel relSum82_4 (input 938) M11FrameADDI.tr3416 M11FrameADDI.rrel3468
def g82 : Cert (base vs cs) := Cert.minRel 82 relSum82_5 M11FrameADDI.tr3411 M11FrameADDI.tr3415 M11FrameADDI.tr3421 (by rfl) M11FrameADDI.rrel3475
def relSum83_0 : Cert (base vs cs) := Cert.plusRel relZero (input 83) M11FrameADDI.tr86 M11FrameADDI.rrel3476
def relSum83_1 : Cert (base vs cs) := Cert.plusRel relSum83_0 (input 511) M11FrameADDI.tr3422 M11FrameADDI.rrel3480
def relSum83_2 : Cert (base vs cs) := Cert.plusRel relSum83_1 (input 512) M11FrameADDI.tr3426 M11FrameADDI.rrel3488
def relSum83_3 : Cert (base vs cs) := Cert.plusRel relSum83_2 (input 513) M11FrameADDI.tr3430 M11FrameADDI.rrel3501
def relSum83_4 : Cert (base vs cs) := Cert.plusRel relSum83_3 (input 890) M11FrameADDI.tr3432 M11FrameADDI.rrel3508
def relSum83_5 : Cert (base vs cs) := Cert.plusRel relSum83_4 (input 892) M11FrameADDI.tr3435 M11FrameADDI.rrel3512
def g83 : Cert (base vs cs) := Cert.minRel 83 relSum83_5 M11FrameADDI.tr3429 M11FrameADDI.tr3434 M11FrameADDI.tr3440 (by rfl) M11FrameADDI.rrel3521
def relSum84_0 : Cert (base vs cs) := Cert.plusRel relZero (input 84) M11FrameADDI.tr87 M11FrameADDI.rrel3522
def relSum84_1 : Cert (base vs cs) := Cert.plusRel relSum84_0 (input 551) M11FrameADDI.tr3441 M11FrameADDI.rrel3526
def relSum84_2 : Cert (base vs cs) := Cert.plusRel relSum84_1 (input 552) M11FrameADDI.tr3444 M11FrameADDI.rrel3533
def relSum84_3 : Cert (base vs cs) := Cert.plusRel relSum84_2 (input 553) M11FrameADDI.tr3449 M11FrameADDI.rrel3544
def relSum84_4 : Cert (base vs cs) := Cert.plusRel relSum84_3 (input 940) M11FrameADDI.tr3451 M11FrameADDI.rrel3551
def relSum84_5 : Cert (base vs cs) := Cert.plusRel relSum84_4 (input 941) M11FrameADDI.tr3454 M11FrameADDI.rrel3555
def g84 : Cert (base vs cs) := Cert.minRel 84 relSum84_5 M11FrameADDI.tr3448 M11FrameADDI.tr3453 M11FrameADDI.tr3459 (by rfl) M11FrameADDI.rrel3563
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum85_0 : Cert (base vs cs) := Cert.plusRel relZero (input 85) M11FrameADDI.tr88 M11FrameADDI.rrel3564
def relSum85_1 : Cert (base vs cs) := Cert.plusRel relSum85_0 (input 722) M11FrameADDI.tr3460 M11FrameADDI.rrel3565
def relSum85_2 : Cert (base vs cs) := Cert.plusRel relSum85_1 (g26) M11FrameADDI.tr3463 M11FrameADDI.rrel3574
def relSum85_3 : Cert (base vs cs) := Cert.plusRel relSum85_2 (g36) M11FrameADDI.tr3491 M11FrameADDI.rrel3607
def g85 : Cert (base vs cs) := Cert.minRel 85 relSum85_3 M11FrameADDI.tr3481 M11FrameADDI.tr3490 M11FrameADDI.tr3503 (by rfl) M11FrameADDI.rrel3647
def relSum86_0 : Cert (base vs cs) := Cert.plusRel relZero (input 86) M11FrameADDI.tr89 M11FrameADDI.rrel3648
def relSum86_1 : Cert (base vs cs) := Cert.plusRel relSum86_0 (input 742) M11FrameADDI.tr3504 M11FrameADDI.rrel3649
def relSum86_2 : Cert (base vs cs) := Cert.plusRel relSum86_1 (input 744) M11FrameADDI.tr3506 M11FrameADDI.rrel3653
def relSum86_3 : Cert (base vs cs) := Cert.plusRel relSum86_2 (g85) M11FrameADDI.tr3514 M11FrameADDI.rrel3683
def g86 : Cert (base vs cs) := Cert.minRel 86 relSum86_3 M11FrameADDI.tr3502 M11FrameADDI.tr3513 M11FrameADDI.tr3523 (by rfl) M11FrameADDI.rrel3704
def relSum87_0 : Cert (base vs cs) := Cert.plusRel relZero (input 87) M11FrameADDI.tr90 M11FrameADDI.rrel3705
def relSum87_1 : Cert (base vs cs) := Cert.plusRel relSum87_0 (g86) M11FrameADDI.tr3524 M11FrameADDI.rrel3716
def g87 : Cert (base vs cs) := Cert.minRel 87 relSum87_1 M11FrameADDI.tr3522 M11FrameADDI.tr3464 M11FrameADDI.tr3527 (by rfl) M11FrameADDI.rrel3728
def relSum88_0 : Cert (base vs cs) := Cert.plusRel relZero (input 88) M11FrameADDI.tr91 M11FrameADDI.rrel3729
def relSum88_1 : Cert (base vs cs) := Cert.plusRel relSum88_0 (input 302) M11FrameADDI.tr3528 M11FrameADDI.rrel3732
def relSum88_2 : Cert (base vs cs) := Cert.plusRel relSum88_1 (input 303) M11FrameADDI.tr3533 M11FrameADDI.rrel3741
def relSum88_3 : Cert (base vs cs) := Cert.plusRel relSum88_2 (input 319) M11FrameADDI.tr3541 M11FrameADDI.rrel3762
def relSum88_4 : Cert (base vs cs) := Cert.plusRel relSum88_3 (input 561) M11FrameADDI.tr3542 M11FrameADDI.rrel3772
def relSum88_5 : Cert (base vs cs) := Cert.plusRel relSum88_4 (input 597) M11FrameADDI.tr3545 M11FrameADDI.rrel3776
def relSum88_6 : Cert (base vs cs) := Cert.plusRel relSum88_5 (input 598) M11FrameADDI.tr3549 M11FrameADDI.rrel3781
def relSum88_7 : Cert (base vs cs) := Cert.plusRel relSum88_6 (g28) M11FrameADDI.tr3590 M11FrameADDI.rrel3835
def g88 : Cert (base vs cs) := Cert.minRel 88 relSum88_7 M11FrameADDI.tr3580 M11FrameADDI.tr3589 M11FrameADDI.tr3607 (by rfl) M11FrameADDI.rrel3878
def relSum89_0 : Cert (base vs cs) := Cert.plusRel relZero (input 89) M11FrameADDI.tr92 M11FrameADDI.rrel3879
def relSum89_1 : Cert (base vs cs) := Cert.plusRel relSum89_0 (input 318) M11FrameADDI.tr3608 M11FrameADDI.rrel3882
def relSum89_2 : Cert (base vs cs) := Cert.plusRel relSum89_1 (input 342) M11FrameADDI.tr3611 M11FrameADDI.rrel3889
def relSum89_3 : Cert (base vs cs) := Cert.plusRel relSum89_2 (input 619) M11FrameADDI.tr3612 M11FrameADDI.rrel3893
def relSum89_4 : Cert (base vs cs) := Cert.plusRel relSum89_3 (input 621) M11FrameADDI.tr3614 M11FrameADDI.rrel3895
def relSum89_5 : Cert (base vs cs) := Cert.plusRel relSum89_4 (input 622) M11FrameADDI.tr3618 M11FrameADDI.rrel3900
def relSum89_6 : Cert (base vs cs) := Cert.plusRel relSum89_5 (g88) M11FrameADDI.tr3676 M11FrameADDI.rrel3992
def g89 : Cert (base vs cs) := Cert.minRel 89 relSum89_6 M11FrameADDI.tr3663 M11FrameADDI.tr3675 M11FrameADDI.tr3713 (by rfl) M11FrameADDI.rrel4039
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum90_0 : Cert (base vs cs) := Cert.plusRel relZero (input 90) M11FrameADDI.tr93 M11FrameADDI.rrel4040
def relSum90_1 : Cert (base vs cs) := Cert.plusRel relSum90_0 (input 314) M11FrameADDI.tr3714 M11FrameADDI.rrel4044
def relSum90_2 : Cert (base vs cs) := Cert.plusRel relSum90_1 (input 315) M11FrameADDI.tr3719 M11FrameADDI.rrel4052
def relSum90_3 : Cert (base vs cs) := Cert.plusRel relSum90_2 (input 338) M11FrameADDI.tr3727 M11FrameADDI.rrel4074
def relSum90_4 : Cert (base vs cs) := Cert.plusRel relSum90_3 (input 593) M11FrameADDI.tr3728 M11FrameADDI.rrel4084
def relSum90_5 : Cert (base vs cs) := Cert.plusRel relSum90_4 (input 615) M11FrameADDI.tr3731 M11FrameADDI.rrel4088
def relSum90_6 : Cert (base vs cs) := Cert.plusRel relSum90_5 (input 617) M11FrameADDI.tr3735 M11FrameADDI.rrel4093
def relSum90_7 : Cert (base vs cs) := Cert.plusRel relSum90_6 (g29) M11FrameADDI.tr3774 M11FrameADDI.rrel4141
def g90 : Cert (base vs cs) := Cert.minRel 90 relSum90_7 M11FrameADDI.tr3764 M11FrameADDI.tr3773 M11FrameADDI.tr3791 (by rfl) M11FrameADDI.rrel4180
def relSum91_0 : Cert (base vs cs) := Cert.plusRel relZero (input 91) M11FrameADDI.tr94 M11FrameADDI.rrel4181
def relSum91_1 : Cert (base vs cs) := Cert.plusRel relSum91_0 (input 339) M11FrameADDI.tr3792 M11FrameADDI.rrel4184
def relSum91_2 : Cert (base vs cs) := Cert.plusRel relSum91_1 (input 348) M11FrameADDI.tr3795 M11FrameADDI.rrel4192
def relSum91_3 : Cert (base vs cs) := Cert.plusRel relSum91_2 (input 646) M11FrameADDI.tr3796 M11FrameADDI.rrel4196
def relSum91_4 : Cert (base vs cs) := Cert.plusRel relSum91_3 (input 648) M11FrameADDI.tr3798 M11FrameADDI.rrel4199
def relSum91_5 : Cert (base vs cs) := Cert.plusRel relSum91_4 (input 649) M11FrameADDI.tr3802 M11FrameADDI.rrel4204
def relSum91_6 : Cert (base vs cs) := Cert.plusRel relSum91_5 (g90) M11FrameADDI.tr3858 M11FrameADDI.rrel4289
def g91 : Cert (base vs cs) := Cert.minRel 91 relSum91_6 M11FrameADDI.tr3845 M11FrameADDI.tr3857 M11FrameADDI.tr3892 (by rfl) M11FrameADDI.rrel4335
def relSum92_0 : Cert (base vs cs) := Cert.plusRel relZero (input 92) M11FrameADDI.tr95 M11FrameADDI.rrel4336
def relSum92_1 : Cert (base vs cs) := Cert.plusRel relSum92_0 (input 389) M11FrameADDI.tr3893 M11FrameADDI.rrel4340
def relSum92_2 : Cert (base vs cs) := Cert.plusRel relSum92_1 (input 401) M11FrameADDI.tr3898 M11FrameADDI.rrel4350
def relSum92_3 : Cert (base vs cs) := Cert.plusRel relSum92_2 (input 402) M11FrameADDI.tr3907 M11FrameADDI.rrel4369
def relSum92_4 : Cert (base vs cs) := Cert.plusRel relSum92_3 (input 716) M11FrameADDI.tr3909 M11FrameADDI.rrel4381
def relSum92_5 : Cert (base vs cs) := Cert.plusRel relSum92_4 (input 732) M11FrameADDI.tr3911 M11FrameADDI.rrel4385
def relSum92_6 : Cert (base vs cs) := Cert.plusRel relSum92_5 (input 734) M11FrameADDI.tr3915 M11FrameADDI.rrel4390
def relSum92_7 : Cert (base vs cs) := Cert.plusRel relSum92_6 (g30) M11FrameADDI.tr3963 M11FrameADDI.rrel4446
def g92 : Cert (base vs cs) := Cert.minRel 92 relSum92_7 M11FrameADDI.tr3953 M11FrameADDI.tr3962 M11FrameADDI.tr4001 (by rfl) M11FrameADDI.rrel4494
def relSum93_0 : Cert (base vs cs) := Cert.plusRel relZero (input 93) M11FrameADDI.tr96 M11FrameADDI.rrel4495
def relSum93_1 : Cert (base vs cs) := Cert.plusRel relSum93_0 (input 418) M11FrameADDI.tr4002 M11FrameADDI.rrel4498
def relSum93_2 : Cert (base vs cs) := Cert.plusRel relSum93_1 (input 419) M11FrameADDI.tr4007 M11FrameADDI.rrel4504
def relSum93_3 : Cert (base vs cs) := Cert.plusRel relSum93_2 (input 736) M11FrameADDI.tr4008 M11FrameADDI.rrel4510
def relSum93_4 : Cert (base vs cs) := Cert.plusRel relSum93_3 (input 758) M11FrameADDI.tr4010 M11FrameADDI.rrel4514
def relSum93_5 : Cert (base vs cs) := Cert.plusRel relSum93_4 (input 759) M11FrameADDI.tr4013 M11FrameADDI.rrel4518
def relSum93_6 : Cert (base vs cs) := Cert.plusRel relSum93_5 (g92) M11FrameADDI.tr4036 M11FrameADDI.rrel4651
def g93 : Cert (base vs cs) := Cert.minRel 93 relSum93_6 M11FrameADDI.tr4027 M11FrameADDI.tr4035 M11FrameADDI.tr4053 (by rfl) M11FrameADDI.rrel4716
def relSum94_0 : Cert (base vs cs) := Cert.plusRel relZero (input 94) M11FrameADDI.tr97 M11FrameADDI.rrel4717
def relSum94_1 : Cert (base vs cs) := Cert.plusRel relSum94_0 (input 420) M11FrameADDI.tr4054 M11FrameADDI.rrel4721
def relSum94_2 : Cert (base vs cs) := Cert.plusRel relSum94_1 (input 421) M11FrameADDI.tr4058 M11FrameADDI.rrel4729
def relSum94_3 : Cert (base vs cs) := Cert.plusRel relSum94_2 (input 436) M11FrameADDI.tr4063 M11FrameADDI.rrel4743
def relSum94_4 : Cert (base vs cs) := Cert.plusRel relSum94_3 (input 743) M11FrameADDI.tr4064 M11FrameADDI.rrel4749
def relSum94_5 : Cert (base vs cs) := Cert.plusRel relSum94_4 (input 761) M11FrameADDI.tr4067 M11FrameADDI.rrel4753
def relSum94_6 : Cert (base vs cs) := Cert.plusRel relSum94_5 (input 763) M11FrameADDI.tr4069 M11FrameADDI.rrel4759
def relSum94_7 : Cert (base vs cs) := Cert.plusRel relSum94_6 (g87) M11FrameADDI.tr4110 M11FrameADDI.rrel4820
def g94 : Cert (base vs cs) := Cert.minRel 94 relSum94_7 M11FrameADDI.tr4102 M11FrameADDI.tr4109 M11FrameADDI.tr4139 (by rfl) M11FrameADDI.rrel4869
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum95_0 : Cert (base vs cs) := Cert.plusRel relZero (input 95) M11FrameADDI.tr98 M11FrameADDI.rrel4870
def relSum95_1 : Cert (base vs cs) := Cert.plusRel relSum95_0 (input 437) M11FrameADDI.tr4140 M11FrameADDI.rrel4874
def relSum95_2 : Cert (base vs cs) := Cert.plusRel relSum95_1 (input 452) M11FrameADDI.tr4145 M11FrameADDI.rrel4885
def relSum95_3 : Cert (base vs cs) := Cert.plusRel relSum95_2 (input 784) M11FrameADDI.tr4147 M11FrameADDI.rrel4892
def relSum95_4 : Cert (base vs cs) := Cert.plusRel relSum95_3 (input 786) M11FrameADDI.tr4149 M11FrameADDI.rrel4896
def relSum95_5 : Cert (base vs cs) := Cert.plusRel relSum95_4 (input 787) M11FrameADDI.tr4152 M11FrameADDI.rrel4900
def relSum95_6 : Cert (base vs cs) := Cert.plusRel relSum95_5 (g94) M11FrameADDI.tr4179 M11FrameADDI.rrel5004
def g95 : Cert (base vs cs) := Cert.minRel 95 relSum95_6 M11FrameADDI.tr4169 M11FrameADDI.tr4178 M11FrameADDI.tr4184 (by rfl) M11FrameADDI.rrel5051
def relSum96_0 : Cert (base vs cs) := Cert.plusRel relZero (input 96) M11FrameADDI.tr99 M11FrameADDI.rrel5052
def relSum96_1 : Cert (base vs cs) := Cert.plusRel relSum96_0 (input 451) M11FrameADDI.tr4185 M11FrameADDI.rrel5056
def relSum96_2 : Cert (base vs cs) := Cert.plusRel relSum96_1 (input 460) M11FrameADDI.tr4190 M11FrameADDI.rrel5066
def relSum96_3 : Cert (base vs cs) := Cert.plusRel relSum96_2 (input 461) M11FrameADDI.tr4198 M11FrameADDI.rrel5078
def relSum96_4 : Cert (base vs cs) := Cert.plusRel relSum96_3 (input 807) M11FrameADDI.tr4200 M11FrameADDI.rrel5089
def relSum96_5 : Cert (base vs cs) := Cert.plusRel relSum96_4 (input 817) M11FrameADDI.tr4203 M11FrameADDI.rrel5093
def relSum96_6 : Cert (base vs cs) := Cert.plusRel relSum96_5 (input 819) M11FrameADDI.tr4206 M11FrameADDI.rrel5097
def relSum96_7 : Cert (base vs cs) := Cert.plusRel relSum96_6 (g32) M11FrameADDI.tr4251 M11FrameADDI.rrel5158
def g96 : Cert (base vs cs) := Cert.minRel 96 relSum96_7 M11FrameADDI.tr4242 M11FrameADDI.tr4250 M11FrameADDI.tr4284 (by rfl) M11FrameADDI.rrel5204
def relSum97_0 : Cert (base vs cs) := Cert.plusRel relZero (input 97) M11FrameADDI.tr100 M11FrameADDI.rrel5205
def relSum97_1 : Cert (base vs cs) := Cert.plusRel relSum97_0 (input 434) M11FrameADDI.tr4285 M11FrameADDI.rrel5208
def relSum97_2 : Cert (base vs cs) := Cert.plusRel relSum97_1 (input 449) M11FrameADDI.tr4290 M11FrameADDI.rrel5217
def relSum97_3 : Cert (base vs cs) := Cert.plusRel relSum97_2 (input 450) M11FrameADDI.tr4295 M11FrameADDI.rrel5227
def relSum97_4 : Cert (base vs cs) := Cert.plusRel relSum97_3 (input 781) M11FrameADDI.tr4297 M11FrameADDI.rrel5234
def relSum97_5 : Cert (base vs cs) := Cert.plusRel relSum97_4 (input 801) M11FrameADDI.tr4299 M11FrameADDI.rrel5237
def relSum97_6 : Cert (base vs cs) := Cert.plusRel relSum97_5 (input 803) M11FrameADDI.tr4301 M11FrameADDI.rrel5243
def relSum97_7 : Cert (base vs cs) := Cert.plusRel relSum97_6 (g31) M11FrameADDI.tr4340 M11FrameADDI.rrel5309
def g97 : Cert (base vs cs) := Cert.minRel 97 relSum97_7 M11FrameADDI.tr4331 M11FrameADDI.tr4339 M11FrameADDI.tr4362 (by rfl) M11FrameADDI.rrel5354
def relSum98_0 : Cert (base vs cs) := Cert.plusRel relZero (input 98) M11FrameADDI.tr101 M11FrameADDI.rrel5355
def relSum98_1 : Cert (base vs cs) := Cert.plusRel relSum98_0 (input 789) M11FrameADDI.tr4363 M11FrameADDI.rrel5356
def relSum98_2 : Cert (base vs cs) := Cert.plusRel relSum98_1 (g95) M11FrameADDI.tr4384 M11FrameADDI.rrel5401
def relSum98_3 : Cert (base vs cs) := Cert.plusRel relSum98_2 (g96) M11FrameADDI.tr4634 M11FrameADDI.rrel5715
def g98 : Cert (base vs cs) := Cert.minRel 98 relSum98_3 M11FrameADDI.tr4560 M11FrameADDI.tr4633 M11FrameADDI.tr4659 (by rfl) M11FrameADDI.rrel5991
def relSum99_0 : Cert (base vs cs) := Cert.plusRel relZero (input 99) M11FrameADDI.tr102 M11FrameADDI.rrel5992
def relSum99_1 : Cert (base vs cs) := Cert.plusRel relSum99_0 (input 806) M11FrameADDI.tr4660 M11FrameADDI.rrel5993
def relSum99_2 : Cert (base vs cs) := Cert.plusRel relSum99_1 (input 808) M11FrameADDI.tr4662 M11FrameADDI.rrel5997
def relSum99_3 : Cert (base vs cs) := Cert.plusRel relSum99_2 (g98) M11FrameADDI.tr4707 M11FrameADDI.rrel6248
def g99 : Cert (base vs cs) := Cert.minRel 99 relSum99_3 M11FrameADDI.tr4658 M11FrameADDI.tr4706 M11FrameADDI.tr4739 (by rfl) M11FrameADDI.rrel6364
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum100_0 : Cert (base vs cs) := Cert.plusRel relZero (input 100) M11FrameADDI.tr103 M11FrameADDI.rrel6365
def relSum100_1 : Cert (base vs cs) := Cert.plusRel relSum100_0 (g99) M11FrameADDI.tr4778 M11FrameADDI.rrel6475
def g100 : Cert (base vs cs) := Cert.minRel 100 relSum100_1 M11FrameADDI.tr4738 M11FrameADDI.tr4777 M11FrameADDI.tr4792 (by rfl) M11FrameADDI.rrel6571
def relSum101_0 : Cert (base vs cs) := Cert.plusRel relZero (input 101) M11FrameADDI.tr104 M11FrameADDI.rrel6572
def relSum101_1 : Cert (base vs cs) := Cert.plusRel relSum101_0 (input 435) M11FrameADDI.tr4793 M11FrameADDI.rrel6576
def relSum101_2 : Cert (base vs cs) := Cert.plusRel relSum101_1 (input 782) M11FrameADDI.tr4795 M11FrameADDI.rrel6579
def relSum101_3 : Cert (base vs cs) := Cert.plusRel relSum101_2 (input 785) M11FrameADDI.tr4797 M11FrameADDI.rrel6582
def relSum101_4 : Cert (base vs cs) := Cert.plusRel relSum101_3 (g100) M11FrameADDI.tr4830 M11FrameADDI.rrel6675
def g101 : Cert (base vs cs) := Cert.minRel 101 relSum101_4 M11FrameADDI.tr4819 M11FrameADDI.tr4829 M11FrameADDI.tr4847 (by rfl) M11FrameADDI.rrel6746
def relSum102_0 : Cert (base vs cs) := Cert.plusRel relZero (input 102) M11FrameADDI.tr105 M11FrameADDI.rrel6747
def relSum102_1 : Cert (base vs cs) := Cert.plusRel relSum102_0 (input 762) M11FrameADDI.tr4848 M11FrameADDI.rrel6748
def relSum102_2 : Cert (base vs cs) := Cert.plusRel relSum102_1 (input 780) M11FrameADDI.tr4850 M11FrameADDI.rrel6752
def relSum102_3 : Cert (base vs cs) := Cert.plusRel relSum102_2 (input 783) M11FrameADDI.tr4852 M11FrameADDI.rrel6756
def relSum102_4 : Cert (base vs cs) := Cert.plusRel relSum102_3 (g97) M11FrameADDI.tr4864 M11FrameADDI.rrel6801
def relSum102_5 : Cert (base vs cs) := Cert.plusRel relSum102_4 (g101) M11FrameADDI.tr5037 M11FrameADDI.rrel7083
def g102 : Cert (base vs cs) := Cert.minRel 102 relSum102_5 M11FrameADDI.tr5007 M11FrameADDI.tr5036 M11FrameADDI.tr5107 (by rfl) M11FrameADDI.rrel7294
def relSum103_0 : Cert (base vs cs) := Cert.plusRel relZero (input 103) M11FrameADDI.tr106 M11FrameADDI.rrel7295
def relSum103_1 : Cert (base vs cs) := Cert.plusRel relSum103_0 (input 804) M11FrameADDI.tr5108 M11FrameADDI.rrel7296
def relSum103_2 : Cert (base vs cs) := Cert.plusRel relSum103_1 (input 805) M11FrameADDI.tr5109 M11FrameADDI.rrel7297
def relSum103_3 : Cert (base vs cs) := Cert.plusRel relSum103_2 (g102) M11FrameADDI.tr5133 M11FrameADDI.rrel7534
def g103 : Cert (base vs cs) := Cert.minRel 103 relSum103_3 M11FrameADDI.tr5106 M11FrameADDI.tr5132 M11FrameADDI.tr5162 (by rfl) M11FrameADDI.rrel7652
def relSum104_0 : Cert (base vs cs) := Cert.plusRel relZero (input 104) M11FrameADDI.tr107 M11FrameADDI.rrel7653
def relSum104_1 : Cert (base vs cs) := Cert.plusRel relSum104_0 (g103) M11FrameADDI.tr5181 M11FrameADDI.rrel7743
def g104 : Cert (base vs cs) := Cert.minRel 104 relSum104_1 M11FrameADDI.tr5161 M11FrameADDI.tr5180 M11FrameADDI.tr5199 (by rfl) M11FrameADDI.rrel7876
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum105_0 : Cert (base vs cs) := Cert.plusRel relZero (input 105) M11FrameADDI.tr108 M11FrameADDI.rrel7877
def relSum105_1 : Cert (base vs cs) := Cert.plusRel relSum105_0 (input 818) M11FrameADDI.tr5200 M11FrameADDI.rrel7878
def relSum105_2 : Cert (base vs cs) := Cert.plusRel relSum105_1 (g104) M11FrameADDI.tr5228 M11FrameADDI.rrel7932
def g105 : Cert (base vs cs) := Cert.minRel 105 relSum105_2 M11FrameADDI.tr5189 M11FrameADDI.tr5227 M11FrameADDI.tr5248 (by rfl) M11FrameADDI.rrel8003
def relSum106_0 : Cert (base vs cs) := Cert.plusRel relZero (input 106) M11FrameADDI.tr109 M11FrameADDI.rrel8004
def relSum106_1 : Cert (base vs cs) := Cert.plusRel relSum106_0 (input 830) M11FrameADDI.tr5249 M11FrameADDI.rrel8005
def relSum106_2 : Cert (base vs cs) := Cert.plusRel relSum106_1 (g105) M11FrameADDI.tr5252 M11FrameADDI.rrel8049
def g106 : Cert (base vs cs) := Cert.minRel 106 relSum106_2 M11FrameADDI.tr5247 M11FrameADDI.tr5251 M11FrameADDI.tr5254 (by rfl) M11FrameADDI.rrel8094
def relSum107_0 : Cert (base vs cs) := Cert.plusRel relZero (input 107) M11FrameADDI.tr110 M11FrameADDI.rrel8095
def relSum107_1 : Cert (base vs cs) := Cert.plusRel relSum107_0 (g106) M11FrameADDI.tr5272 M11FrameADDI.rrel8122
def g107 : Cert (base vs cs) := Cert.minRel 107 relSum107_1 M11FrameADDI.tr5253 M11FrameADDI.tr5271 M11FrameADDI.tr5278 (by rfl) M11FrameADDI.rrel8150
def relSum108_0 : Cert (base vs cs) := Cert.plusRel relZero (input 108) M11FrameADDI.tr111 M11FrameADDI.rrel8151
def relSum108_1 : Cert (base vs cs) := Cert.plusRel relSum108_0 (input 433) M11FrameADDI.tr5279 M11FrameADDI.rrel8154
def relSum108_2 : Cert (base vs cs) := Cert.plusRel relSum108_1 (input 778) M11FrameADDI.tr5281 M11FrameADDI.rrel8157
def relSum108_3 : Cert (base vs cs) := Cert.plusRel relSum108_2 (g107) M11FrameADDI.tr5306 M11FrameADDI.rrel8198
def g108 : Cert (base vs cs) := Cert.minRel 108 relSum108_3 M11FrameADDI.tr5298 M11FrameADDI.tr5305 M11FrameADDI.tr5313 (by rfl) M11FrameADDI.rrel8233
def relSum109_0 : Cert (base vs cs) := Cert.plusRel relZero (input 109) M11FrameADDI.tr112 M11FrameADDI.rrel8234
def relSum109_1 : Cert (base vs cs) := Cert.plusRel relSum109_0 (input 779) M11FrameADDI.tr5314 M11FrameADDI.rrel8235
def relSum109_2 : Cert (base vs cs) := Cert.plusRel relSum109_1 (g108) M11FrameADDI.tr5320 M11FrameADDI.rrel8253
def g109 : Cert (base vs cs) := Cert.minRel 109 relSum109_2 M11FrameADDI.tr5310 M11FrameADDI.tr5319 M11FrameADDI.tr5322 (by rfl) M11FrameADDI.rrel8263
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum110_0 : Cert (base vs cs) := Cert.plusRel relZero (input 110) M11FrameADDI.tr113 M11FrameADDI.rrel8264
def relSum110_1 : Cert (base vs cs) := Cert.plusRel relSum110_0 (input 740) M11FrameADDI.tr5323 M11FrameADDI.rrel8265
def relSum110_2 : Cert (base vs cs) := Cert.plusRel relSum110_1 (input 741) M11FrameADDI.tr5324 M11FrameADDI.rrel8266
def relSum110_3 : Cert (base vs cs) := Cert.plusRel relSum110_2 (g60) M11FrameADDI.tr5329 M11FrameADDI.rrel8277
def relSum110_4 : Cert (base vs cs) := Cert.plusRel relSum110_3 (g109) M11FrameADDI.tr5342 M11FrameADDI.rrel8293
def g110 : Cert (base vs cs) := Cert.minRel 110 relSum110_4 M11FrameADDI.tr5336 M11FrameADDI.tr5341 M11FrameADDI.tr5344 (by rfl) M11FrameADDI.rrel8303
def relSum111_0 : Cert (base vs cs) := Cert.plusRel relZero (input 111) M11FrameADDI.tr114 M11FrameADDI.rrel8304
def relSum111_1 : Cert (base vs cs) := Cert.plusRel relSum111_0 (g110) M11FrameADDI.tr5347 M11FrameADDI.rrel8310
def g111 : Cert (base vs cs) := Cert.minRel 111 relSum111_1 M11FrameADDI.tr5343 M11FrameADDI.tr5346 M11FrameADDI.tr5343 (by rfl) M11FrameADDI.rrel8314
def relSum112_0 : Cert (base vs cs) := Cert.plusRel relZero (input 112) M11FrameADDI.tr115 M11FrameADDI.rrel8315
def relSum112_1 : Cert (base vs cs) := Cert.plusRel relSum112_0 (g111) M11FrameADDI.tr5349 M11FrameADDI.rrel8319
def g112 : Cert (base vs cs) := Cert.minRel 112 relSum112_1 M11FrameADDI.tr4865 M11FrameADDI.tr5348 M11FrameADDI.tr5350 (by rfl) M11FrameADDI.rrel8320
def relSum113_0 : Cert (base vs cs) := Cert.plusRel relZero (input 113) M11FrameADDI.tr116 M11FrameADDI.rrel8321
def relSum113_1 : Cert (base vs cs) := Cert.plusRel relSum113_0 (input 735) M11FrameADDI.tr5351 M11FrameADDI.rrel8322
def relSum113_2 : Cert (base vs cs) := Cert.plusRel relSum113_1 (input 738) M11FrameADDI.tr5352 M11FrameADDI.rrel8323
def relSum113_3 : Cert (base vs cs) := Cert.plusRel relSum113_2 (g93) M11FrameADDI.tr5364 M11FrameADDI.rrel8371
def relSum113_4 : Cert (base vs cs) := Cert.plusRel relSum113_3 (g112) M11FrameADDI.tr5434 M11FrameADDI.rrel8455
def g113 : Cert (base vs cs) := Cert.minRel 113 relSum113_4 M11FrameADDI.tr5412 M11FrameADDI.tr5433 M11FrameADDI.tr5443 (by rfl) M11FrameADDI.rrel8531
def relSum114_0 : Cert (base vs cs) := Cert.plusRel relZero (input 114) M11FrameADDI.tr117 M11FrameADDI.rrel8532
def relSum114_1 : Cert (base vs cs) := Cert.plusRel relSum114_0 (input 760) M11FrameADDI.tr5444 M11FrameADDI.rrel8533
def relSum114_2 : Cert (base vs cs) := Cert.plusRel relSum114_1 (g113) M11FrameADDI.tr5462 M11FrameADDI.rrel8616
def g114 : Cert (base vs cs) := Cert.minRel 114 relSum114_2 M11FrameADDI.tr5442 M11FrameADDI.tr5461 M11FrameADDI.tr5478 (by rfl) M11FrameADDI.rrel8664
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum115_0 : Cert (base vs cs) := Cert.plusRel relZero (input 115) M11FrameADDI.tr118 M11FrameADDI.rrel8665
def relSum115_1 : Cert (base vs cs) := Cert.plusRel relSum115_0 (input 777) M11FrameADDI.tr5479 M11FrameADDI.rrel8666
def relSum115_2 : Cert (base vs cs) := Cert.plusRel relSum115_1 (g114) M11FrameADDI.tr5488 M11FrameADDI.rrel8691
def g115 : Cert (base vs cs) := Cert.minRel 115 relSum115_2 M11FrameADDI.tr5471 M11FrameADDI.tr5487 M11FrameADDI.tr5471 (by rfl) M11FrameADDI.rrel8702
def relSum116_0 : Cert (base vs cs) := Cert.plusRel relZero (input 116) M11FrameADDI.tr119 M11FrameADDI.rrel8703
def relSum116_1 : Cert (base vs cs) := Cert.plusRel relSum116_0 (g115) M11FrameADDI.tr5497 M11FrameADDI.rrel8713
def g116 : Cert (base vs cs) := Cert.minRel 116 relSum116_1 M11FrameADDI.tr5470 M11FrameADDI.tr5496 M11FrameADDI.tr5498 (by rfl) M11FrameADDI.rrel8724
def relSum117_0 : Cert (base vs cs) := Cert.plusRel relZero (input 117) M11FrameADDI.tr120 M11FrameADDI.rrel8725
def relSum117_1 : Cert (base vs cs) := Cert.plusRel relSum117_0 (input 713) M11FrameADDI.tr5499 M11FrameADDI.rrel8726
def relSum117_2 : Cert (base vs cs) := Cert.plusRel relSum117_1 (input 714) M11FrameADDI.tr5500 M11FrameADDI.rrel8727
def relSum117_3 : Cert (base vs cs) := Cert.plusRel relSum117_2 (g56) M11FrameADDI.tr5506 M11FrameADDI.rrel8740
def relSum117_4 : Cert (base vs cs) := Cert.plusRel relSum117_3 (g116) M11FrameADDI.tr5525 M11FrameADDI.rrel8766
def g117 : Cert (base vs cs) := Cert.minRel 117 relSum117_4 M11FrameADDI.tr5515 M11FrameADDI.tr5524 M11FrameADDI.tr5532 (by rfl) M11FrameADDI.rrel8790
def relSum118_0 : Cert (base vs cs) := Cert.plusRel relZero (input 118) M11FrameADDI.tr121 M11FrameADDI.rrel8791
def relSum118_1 : Cert (base vs cs) := Cert.plusRel relSum118_0 (g117) M11FrameADDI.tr5535 M11FrameADDI.rrel8806
def g118 : Cert (base vs cs) := Cert.minRel 118 relSum118_1 M11FrameADDI.tr5531 M11FrameADDI.tr5534 M11FrameADDI.tr5538 (by rfl) M11FrameADDI.rrel8816
def relSum119_0 : Cert (base vs cs) := Cert.plusRel relZero (input 119) M11FrameADDI.tr122 M11FrameADDI.rrel8817
def relSum119_1 : Cert (base vs cs) := Cert.plusRel relSum119_0 (input 715) M11FrameADDI.tr5540 M11FrameADDI.rrel8819
def relSum119_2 : Cert (base vs cs) := Cert.plusRel relSum119_1 (g57) M11FrameADDI.tr5543 M11FrameADDI.rrel8829
def relSum119_3 : Cert (base vs cs) := Cert.plusRel relSum119_2 (g118) M11FrameADDI.tr5566 M11FrameADDI.rrel8861
def g119 : Cert (base vs cs) := Cert.minRel 119 relSum119_3 M11FrameADDI.tr5560 M11FrameADDI.tr5565 M11FrameADDI.tr5572 (by rfl) M11FrameADDI.rrel8891
end M11FrameADDR
