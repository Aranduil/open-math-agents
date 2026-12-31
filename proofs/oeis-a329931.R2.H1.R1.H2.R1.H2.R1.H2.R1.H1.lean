import OMAReductions.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- A prime strictly between the lower endpoint and the cube.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i^3-i < p ∧ p < i^3

set_option maxHeartbeats 2000000 in
section
set_option maxRecDepth 4096 in
section
private theorem cases465 (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  exacts [⟨100544161, by norm_num⟩, ⟨101194231, by norm_num⟩, ⟨101847103, by norm_num⟩, ⟨102502781, by norm_num⟩, ⟨103161269, by norm_num⟩, ⟨103822531, by norm_num⟩]

private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 476) : Row i := by
  interval_cases i
  exacts [⟨104486663, by norm_num⟩, ⟨105153577, by norm_num⟩, ⟨105823379, by norm_num⟩, ⟨106496011, by norm_num⟩, ⟨107171411, by norm_num⟩, ⟨107849761, by norm_num⟩]

private theorem cases477 (i : ℕ) (lo : 477 ≤ i) (hi : i ≤ 482) : Row i := by
  interval_cases i
  exacts [⟨108530857, by norm_num⟩, ⟨109214923, by norm_num⟩, ⟨109901761, by norm_num⟩, ⟨110591527, by norm_num⟩, ⟨111284171, by norm_num⟩, ⟨111979687, by norm_num⟩]

private theorem cases483 (i : ℕ) (lo : 483 ≤ i) (hi : i ≤ 488) : Row i := by
  interval_cases i
  exacts [⟨112678133, by norm_num⟩, ⟨113379451, by norm_num⟩, ⟨114083653, by norm_num⟩, ⟨114790771, by norm_num⟩, ⟨115500821, by norm_num⟩, ⟨116213791, by norm_num⟩]

private theorem cases489 (i : ℕ) (lo : 489 ≤ i) (hi : i ≤ 494) : Row i := by
  interval_cases i
  exacts [⟨116929691, by norm_num⟩, ⟨117648511, by norm_num⟩, ⟨118370281, by norm_num⟩, ⟨119095001, by norm_num⟩, ⟨119822669, by norm_num⟩, ⟨120553291, by norm_num⟩]

private theorem cases495 (i : ℕ) (lo : 495 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  exacts [⟨121286887, by norm_num⟩, ⟨122023457, by norm_num⟩, ⟨122762977, by norm_num⟩, ⟨123505517, by norm_num⟩, ⟨124251047, by norm_num⟩, ⟨124999507, by norm_num⟩]

private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 506) : Row i := by
  interval_cases i
  exacts [⟨125751013, by norm_num⟩, ⟨126505559, by norm_num⟩, ⟨127263047, by norm_num⟩, ⟨128023561, by norm_num⟩, ⟨128787151, by norm_num⟩, ⟨129553741, by norm_num⟩]

private theorem cases507 (i : ℕ) (lo : 507 ≤ i) (hi : i ≤ 512) : Row i := by
  interval_cases i
  exacts [⟨130323341, by norm_num⟩, ⟨131096039, by norm_num⟩, ⟨131871739, by norm_num⟩, ⟨132650491, by norm_num⟩, ⟨133432333, by norm_num⟩, ⟨134217221, by norm_num⟩]

private theorem cases513 (i : ℕ) (lo : 513 ≤ i) (hi : i ≤ 518) : Row i := by
  interval_cases i
  exacts [⟨135005219, by norm_num⟩, ⟨135796247, by norm_num⟩, ⟨136590451, by norm_num⟩, ⟨137387581, by norm_num⟩, ⟨138187919, by norm_num⟩, ⟨138991319, by norm_num⟩]

private theorem cases519 (i : ℕ) (lo : 519 ≤ i) (hi : i ≤ 524) : Row i := by
  interval_cases i
  exacts [⟨139797857, by norm_num⟩, ⟨140607517, by norm_num⟩, ⟨141420241, by norm_num⟩, ⟨142236137, by norm_num⟩, ⟨143055151, by norm_num⟩, ⟨143877317, by norm_num⟩]

private theorem cases525 (i : ℕ) (lo : 525 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  exacts [⟨144702601, by norm_num⟩, ⟨145531063, by norm_num⟩, ⟨146362663, by norm_num⟩, ⟨147197431, by norm_num⟩, ⟨148035389, by norm_num⟩, ⟨148876489, by norm_num⟩]

private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 536) : Row i := by
  interval_cases i
  exacts [⟨149720783, by norm_num⟩, ⟨150568237, by norm_num⟩, ⟨151418909, by norm_num⟩, ⟨152272781, by norm_num⟩, ⟨153129881, by norm_num⟩, ⟨153990127, by norm_num⟩]

private theorem cases537 (i : ℕ) (lo : 537 ≤ i) (hi : i ≤ 542) : Row i := by
  interval_cases i
  exacts [⟨154853639, by norm_num⟩, ⟨155720351, by norm_num⟩, ⟨156590297, by norm_num⟩, ⟨157463461, by norm_num⟩, ⟨158339899, by norm_num⟩, ⟨159219551, by norm_num⟩]

private theorem cases543 (i : ℕ) (lo : 543 ≤ i) (hi : i ≤ 548) : Row i := by
  interval_cases i
  exacts [⟨160102483, by norm_num⟩, ⟨160988687, by norm_num⟩, ⟨161878091, by norm_num⟩, ⟨162770819, by norm_num⟩, ⟨163666777, by norm_num⟩, ⟨164566063, by norm_num⟩]

private theorem cases549 (i : ℕ) (lo : 549 ≤ i) (hi : i ≤ 554) : Row i := by
  interval_cases i
  exacts [⟨165468613, by norm_num⟩, ⟨166374463, by norm_num⟩, ⟨167283607, by norm_num⟩, ⟨168196073, by norm_num⟩, ⟨169111829, by norm_num⟩, ⟨170030911, by norm_num⟩]

private theorem cases555 (i : ℕ) (lo : 555 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  exacts [⟨170953327, by norm_num⟩, ⟨171879067, by norm_num⟩, ⟨172808137, by norm_num⟩, ⟨173740571, by norm_num⟩, ⟨174676349, by norm_num⟩, ⟨175615469, by norm_num⟩]

private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 566) : Row i := by
  interval_cases i
  exacts [⟨176557921, by norm_num⟩, ⟨177503771, by norm_num⟩, ⟨178453003, by norm_num⟩, ⟨179405609, by norm_num⟩, ⟨180361603, by norm_num⟩, ⟨181320941, by norm_num⟩]

private theorem cases567 (i : ℕ) (lo : 567 ≤ i) (hi : i ≤ 572) : Row i := by
  interval_cases i
  exacts [⟨182283697, by norm_num⟩, ⟨183249881, by norm_num⟩, ⟨184219499, by norm_num⟩, ⟨185192431, by norm_num⟩, ⟨186168847, by norm_num⟩, ⟨187148681, by norm_num⟩]

private theorem cases573 (i : ℕ) (lo : 573 ≤ i) (hi : i ≤ 578) : Row i := by
  interval_cases i
  exacts [⟨188131981, by norm_num⟩, ⟨189118651, by norm_num⟩, ⟨190108837, by norm_num⟩, ⟨191102419, by norm_num⟩, ⟨192099461, by norm_num⟩, ⟨193099987, by norm_num⟩]

private theorem cases579 (i : ℕ) (lo : 579 ≤ i) (hi : i ≤ 584) : Row i := by
  interval_cases i
  exacts [⟨194103971, by norm_num⟩, ⟨195111421, by norm_num⟩, ⟨196122373, by norm_num⟩, ⟨197136803, by norm_num⟩, ⟨198154753, by norm_num⟩, ⟨199176121, by norm_num⟩]

private theorem cases585 (i : ℕ) (lo : 585 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  exacts [⟨200201041, by norm_num⟩, ⟨201229481, by norm_num⟩, ⟨202261417, by norm_num⟩, ⟨203296909, by norm_num⟩, ⟨204335891, by norm_num⟩, ⟨205378423, by norm_num⟩]

private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 596) : Row i := by
  interval_cases i
  exacts [⟨206424481, by norm_num⟩, ⟨207474101, by norm_num⟩, ⟨208527283, by norm_num⟩, ⟨209583991, by norm_num⟩, ⟨210644311, by norm_num⟩, ⟨211708151, by norm_num⟩]

private theorem cases597 (i : ℕ) (lo : 597 ≤ i) (hi : i ≤ 602) : Row i := by
  interval_cases i
  exacts [⟨212775601, by norm_num⟩, ⟨213846599, by norm_num⟩, ⟨214921207, by norm_num⟩, ⟨215999411, by norm_num⟩, ⟨217081217, by norm_num⟩, ⟨218166671, by norm_num⟩]

private theorem cases603 (i : ℕ) (lo : 603 ≤ i) (hi : i ≤ 608) : Row i := by
  interval_cases i
  exacts [⟨219255661, by norm_num⟩, ⟨220348273, by norm_num⟩, ⟨221444521, by norm_num⟩, ⟨222544423, by norm_num⟩, ⟨223647947, by norm_num⟩, ⟨224755117, by norm_num⟩]

private theorem cases609 (i : ℕ) (lo : 609 ≤ i) (hi : i ≤ 614) : Row i := by
  interval_cases i
  exacts [⟨225865963, by norm_num⟩, ⟨226980407, by norm_num⟩, ⟨228098569, by norm_num⟩, ⟨229220377, by norm_num⟩, ⟨230345807, by norm_num⟩, ⟨231474949, by norm_num⟩]

private theorem cases615 (i : ℕ) (lo : 615 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  exacts [⟨232607891, by norm_num⟩, ⟨233744293, by norm_num⟩, ⟨234884497, by norm_num⟩, ⟨236028421, by norm_num⟩, ⟨237176041, by norm_num⟩, ⟨238327391, by norm_num⟩]

private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 626) : Row i := by
  interval_cases i
  exacts [⟨239482447, by norm_num⟩, ⟨240641227, by norm_num⟩, ⟨241803763, by norm_num⟩, ⟨242970017, by norm_num⟩, ⟨244140019, by norm_num⟩, ⟨245313751, by norm_num⟩]

private theorem cases627 (i : ℕ) (lo : 627 ≤ i) (hi : i ≤ 632) : Row i := by
  interval_cases i
  exacts [⟨246491269, by norm_num⟩, ⟨247672549, by norm_num⟩, ⟨248857561, by norm_num⟩, ⟨250046383, by norm_num⟩, ⟨251238961, by norm_num⟩, ⟨252435361, by norm_num⟩]

private theorem cases633 (i : ℕ) (lo : 633 ≤ i) (hi : i ≤ 638) : Row i := by
  interval_cases i
  exacts [⟨253635523, by norm_num⟩, ⟨254839511, by norm_num⟩, ⟨256047257, by norm_num⟩, ⟨257258831, by norm_num⟩, ⟨258474241, by norm_num⟩, ⟨259693451, by norm_num⟩]

private theorem cases639 (i : ℕ) (lo : 639 ≤ i) (hi : i ≤ 644) : Row i := by
  interval_cases i
  exacts [⟨260916529, by norm_num⟩, ⟨262143391, by norm_num⟩, ⟨263374121, by norm_num⟩, ⟨264608647, by norm_num⟩, ⟨265847081, by norm_num⟩, ⟨267089353, by norm_num⟩]

private theorem cases645 (i : ℕ) (lo : 645 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  exacts [⟨268335491, by norm_num⟩, ⟨269585501, by norm_num⟩, ⟨270839377, by norm_num⟩, ⟨272097151, by norm_num⟩, ⟨273358817, by norm_num⟩, ⟨274624351, by norm_num⟩]

private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 656) : Row i := by
  interval_cases i
  exacts [⟨275893811, by norm_num⟩, ⟨277167161, by norm_num⟩, ⟨278444459, by norm_num⟩, ⟨279725639, by norm_num⟩, ⟨281010721, by norm_num⟩, ⟨282299761, by norm_num⟩]

private theorem cases657 (i : ℕ) (lo : 657 ≤ i) (hi : i ≤ 662) : Row i := by
  interval_cases i
  exacts [⟨283592747, by norm_num⟩, ⟨284889691, by norm_num⟩, ⟨286190573, by norm_num⟩, ⟨287495353, by norm_num⟩, ⟨288804137, by norm_num⟩, ⟨290116877, by norm_num⟩]

private theorem cases663 (i : ℕ) (lo : 663 ≤ i) (hi : i ≤ 668) : Row i := by
  interval_cases i
  exacts [⟨291433589, by norm_num⟩, ⟨292754347, by norm_num⟩, ⟨294078991, by norm_num⟩, ⟨295407647, by norm_num⟩, ⟨296740313, by norm_num⟩, ⟨298076969, by norm_num⟩]

private theorem cases669 (i : ℕ) (lo : 669 ≤ i) (hi : i ≤ 674) : Row i := by
  interval_cases i
  exacts [⟨299417669, by norm_num⟩, ⟨300762331, by norm_num⟩, ⟨302111053, by norm_num⟩, ⟨303463781, by norm_num⟩, ⟨304820561, by norm_num⟩, ⟨306181361, by norm_num⟩]

private theorem cases675 (i : ℕ) (lo : 675 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  exacts [⟨307546219, by norm_num⟩, ⟨308915119, by norm_num⟩, ⟨310288061, by norm_num⟩, ⟨311665087, by norm_num⟩, ⟨313046191, by norm_num⟩, ⟨314431333, by norm_num⟩]

private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 686) : Row i := by
  interval_cases i
  exacts [⟨315820573, by norm_num⟩, ⟨317213887, by norm_num⟩, ⟨318611309, by norm_num⟩, ⟨320012821, by norm_num⟩, ⟨321418441, by norm_num⟩, ⟨322828171, by norm_num⟩]

private theorem cases687 (i : ℕ) (lo : 687 ≤ i) (hi : i ≤ 692) : Row i := by
  interval_cases i
  exacts [⟨324242027, by norm_num⟩, ⟨325660003, by norm_num⟩, ⟨327082081, by norm_num⟩, ⟨328508321, by norm_num⟩, ⟨329938723, by norm_num⟩, ⟨331373219, by norm_num⟩]

private theorem cases693 (i : ℕ) (lo : 693 ≤ i) (hi : i ≤ 698) : Row i := by
  interval_cases i
  exacts [⟨332811881, by norm_num⟩, ⟨334254703, by norm_num⟩, ⟨335701687, by norm_num⟩, ⟨337152841, by norm_num⟩, ⟨338608181, by norm_num⟩, ⟨340067699, by norm_num⟩]

private theorem cases699 (i : ℕ) (lo : 699 ≤ i) (hi : i ≤ 704) : Row i := by
  interval_cases i
  exacts [⟨341531447, by norm_num⟩, ⟨342999329, by norm_num⟩, ⟨344471419, by norm_num⟩, ⟨345947711, by norm_num⟩, ⟨347428231, by norm_num⟩, ⟨348913003, by norm_num⟩]

private theorem cases705 (i : ℕ) (lo : 705 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  exacts [⟨350401937, by norm_num⟩, ⟨351895127, by norm_num⟩, ⟨353392547, by norm_num⟩, ⟨354894233, by norm_num⟩, ⟨356400151, by norm_num⟩, ⟨357910297, by norm_num⟩]

private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 716) : Row i := by
  interval_cases i
  exacts [⟨359424733, by norm_num⟩, ⟨360943417, by norm_num⟩, ⟨362466409, by norm_num⟩, ⟨363993671, by norm_num⟩, ⟨365525201, by norm_num⟩, ⟨367061003, by norm_num⟩]

private theorem cases717 (i : ℕ) (lo : 717 ≤ i) (hi : i ≤ 722) : Row i := by
  interval_cases i
  exacts [⟨368601127, by norm_num⟩, ⟨370145533, by norm_num⟩, ⟨371694287, by norm_num⟩, ⟨373247297, by norm_num⟩, ⟨374804693, by norm_num⟩, ⟨376366327, by norm_num⟩]

private theorem cases723 (i : ℕ) (lo : 723 ≤ i) (hi : i ≤ 728) : Row i := by
  interval_cases i
  exacts [⟨377932351, by norm_num⟩, ⟨379502723, by norm_num⟩, ⟨381077413, by norm_num⟩, ⟨382656511, by norm_num⟩, ⟨384239861, by norm_num⟩, ⟨385827647, by norm_num⟩]

private theorem cases729 (i : ℕ) (lo : 729 ≤ i) (hi : i ≤ 734) : Row i := by
  interval_cases i
  exacts [⟨387419761, by norm_num⟩, ⟨389016283, by norm_num⟩, ⟨390617167, by norm_num⟩, ⟨392222437, by norm_num⟩, ⟨393832121, by norm_num⟩, ⟨395446237, by norm_num⟩]

private theorem cases735 (i : ℕ) (lo : 735 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  exacts [⟨397064671, by norm_num⟩, ⟨398687533, by norm_num⟩, ⟨400314841, by norm_num⟩, ⟨401946553, by norm_num⟩, ⟨403582681, by norm_num⟩, ⟨405223267, by norm_num⟩]

private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 746) : Row i := by
  interval_cases i
  exacts [⟨406868281, by norm_num⟩, ⟨408517757, by norm_num⟩, ⟨410171681, by norm_num⟩, ⟨411830059, by norm_num⟩, ⟨413492881, by norm_num⟩, ⟨415160191, by norm_num⟩]

private theorem cases747 (i : ℕ) (lo : 747 ≤ i) (hi : i ≤ 752) : Row i := by
  interval_cases i
  exacts [⟨416831999, by norm_num⟩, ⟨418508273, by norm_num⟩, ⟨420189083, by norm_num⟩, ⟨421874251, by norm_num⟩, ⟨423564077, by norm_num⟩, ⟨425258257, by norm_num⟩]

private theorem cases753 (i : ℕ) (lo : 753 ≤ i) (hi : i ≤ 758) : Row i := by
  interval_cases i
  exacts [⟨426957049, by norm_num⟩, ⟨428660327, by norm_num⟩, ⟨430368137, by norm_num⟩, ⟨432080471, by norm_num⟩, ⟨433797337, by norm_num⟩, ⟨435518771, by norm_num⟩]

private theorem cases759 (i : ℕ) (lo : 759 ≤ i) (hi : i ≤ 764) : Row i := by
  interval_cases i
  exacts [⟨437244721, by norm_num⟩, ⟨438975247, by norm_num⟩, ⟨440710321, by norm_num⟩, ⟨442450003, by norm_num⟩, ⟨444194197, by norm_num⟩, ⟨445942993, by norm_num⟩]
end
end

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 764) : Row i := by
  by_cases hb465 : i ≤ 470
  · exact cases465 i (by omega) hb465
  by_cases hb471 : i ≤ 476
  · exact cases471 i (by omega) hb471
  by_cases hb477 : i ≤ 482
  · exact cases477 i (by omega) hb477
  by_cases hb483 : i ≤ 488
  · exact cases483 i (by omega) hb483
  by_cases hb489 : i ≤ 494
  · exact cases489 i (by omega) hb489
  by_cases hb495 : i ≤ 500
  · exact cases495 i (by omega) hb495
  by_cases hb501 : i ≤ 506
  · exact cases501 i (by omega) hb501
  by_cases hb507 : i ≤ 512
  · exact cases507 i (by omega) hb507
  by_cases hb513 : i ≤ 518
  · exact cases513 i (by omega) hb513
  by_cases hb519 : i ≤ 524
  · exact cases519 i (by omega) hb519
  by_cases hb525 : i ≤ 530
  · exact cases525 i (by omega) hb525
  by_cases hb531 : i ≤ 536
  · exact cases531 i (by omega) hb531
  by_cases hb537 : i ≤ 542
  · exact cases537 i (by omega) hb537
  by_cases hb543 : i ≤ 548
  · exact cases543 i (by omega) hb543
  by_cases hb549 : i ≤ 554
  · exact cases549 i (by omega) hb549
  by_cases hb555 : i ≤ 560
  · exact cases555 i (by omega) hb555
  by_cases hb561 : i ≤ 566
  · exact cases561 i (by omega) hb561
  by_cases hb567 : i ≤ 572
  · exact cases567 i (by omega) hb567
  by_cases hb573 : i ≤ 578
  · exact cases573 i (by omega) hb573
  by_cases hb579 : i ≤ 584
  · exact cases579 i (by omega) hb579
  by_cases hb585 : i ≤ 590
  · exact cases585 i (by omega) hb585
  by_cases hb591 : i ≤ 596
  · exact cases591 i (by omega) hb591
  by_cases hb597 : i ≤ 602
  · exact cases597 i (by omega) hb597
  by_cases hb603 : i ≤ 608
  · exact cases603 i (by omega) hb603
  by_cases hb609 : i ≤ 614
  · exact cases609 i (by omega) hb609
  by_cases hb615 : i ≤ 620
  · exact cases615 i (by omega) hb615
  by_cases hb621 : i ≤ 626
  · exact cases621 i (by omega) hb621
  by_cases hb627 : i ≤ 632
  · exact cases627 i (by omega) hb627
  by_cases hb633 : i ≤ 638
  · exact cases633 i (by omega) hb633
  by_cases hb639 : i ≤ 644
  · exact cases639 i (by omega) hb639
  by_cases hb645 : i ≤ 650
  · exact cases645 i (by omega) hb645
  by_cases hb651 : i ≤ 656
  · exact cases651 i (by omega) hb651
  by_cases hb657 : i ≤ 662
  · exact cases657 i (by omega) hb657
  by_cases hb663 : i ≤ 668
  · exact cases663 i (by omega) hb663
  by_cases hb669 : i ≤ 674
  · exact cases669 i (by omega) hb669
  by_cases hb675 : i ≤ 680
  · exact cases675 i (by omega) hb675
  by_cases hb681 : i ≤ 686
  · exact cases681 i (by omega) hb681
  by_cases hb687 : i ≤ 692
  · exact cases687 i (by omega) hb687
  by_cases hb693 : i ≤ 698
  · exact cases693 i (by omega) hb693
  by_cases hb699 : i ≤ 704
  · exact cases699 i (by omega) hb699
  by_cases hb705 : i ≤ 710
  · exact cases705 i (by omega) hb705
  by_cases hb711 : i ≤ 716
  · exact cases711 i (by omega) hb711
  by_cases hb717 : i ≤ 722
  · exact cases717 i (by omega) hb717
  by_cases hb723 : i ≤ 728
  · exact cases723 i (by omega) hb723
  by_cases hb729 : i ≤ 734
  · exact cases729 i (by omega) hb729
  by_cases hb735 : i ≤ 740
  · exact cases735 i (by omega) hb735
  by_cases hb741 : i ≤ 746
  · exact cases741 i (by omega) hb741
  by_cases hb747 : i ≤ 752
  · exact cases747 i (by omega) hb747
  by_cases hb753 : i ≤ 758
  · exact cases753 i (by omega) hb753
  exact cases759 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
