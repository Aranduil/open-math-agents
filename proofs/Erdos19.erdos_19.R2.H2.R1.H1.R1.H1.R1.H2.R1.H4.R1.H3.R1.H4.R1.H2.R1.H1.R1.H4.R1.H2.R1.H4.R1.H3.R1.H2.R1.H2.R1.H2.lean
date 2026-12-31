import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-! Leaf H2 of H2.R1: VAL classification certificates for sub2. -/

open private getCanonH5 checkOneM0 checkCidEmpty CidCovered cidCovered_of_forall from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
open private get4 set4 checkWConfigFast com_initDeg com_calcAvail0 com_calcAvail com_decNeed com_dfsW forCands buildValidMasks edgesOfAdj popc12 mkBS BS BS.mk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
open private sub2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

namespace E19H3VAL_H2_2
open E19H3VAL

private def checkBatch (cid : Nat) (ts : List (Nat × Nat × List Nat)) : Bool :=
  let (s, _, _, adj5, auts) := getCanonH5 cid
  ts.all fun (nw, m0, ws) => checkOneM0 s nw adj5 m0 auts ws

private lemma mem_batch_exists {cid : Nat} {ts : List (Nat × Nat × List Nat)}
    (h : checkBatch cid ts = true) {p : Nat × Nat}
    (hp : p ∈ ts.map fun t => (t.1, t.2.1)) :
    ∃ ws : List Nat, let (s, _, _, adj5, auts) := getCanonH5 cid; checkOneM0 s p.1 adj5 p.2 auts ws = true := by
  rcases List.mem_map.mp hp with ⟨⟨nw, m0, ws⟩, hmem, rfl⟩
  exact ⟨ws, List.all_eq_true.mp h (nw, m0, ws) hmem⟩

/- Lean frees the memory only between kernel checks, so each batch is checked in small groups. -/
private lemma cb_app {cid : Nat} {a b : List (Nat × Nat × List Nat)}
    (h1 : checkBatch cid a = true) (h2 : checkBatch cid b = true) : checkBatch cid (a ++ b) = true := by
  unfold checkBatch at h1 h2 ⊢
  exact List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨h1, h2⟩)

private lemma nbeqF {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)
private lemma nbleF {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)

private def fcF (av : Nat) (f : Nat → Nat → List (Nat × Nat) → BS → Bool × BS) (l : List (Nat × Nat)) : BS → Bool × BS :=
  List.rec (motive := fun _ => BS → Bool × BS) (fun b => (true, b))
    (fun c r ih b => cond (Nat.beq (Nat.land c.1 av) c.1)
      (Prod.rec (motive := fun _ => Bool × BS) (fun ok b1 => cond ok (ih b1) (false, b1)) (f c.1 c.2 (c :: r) b)) (ih b)) l

private lemma fcF_eq (av : Nat) (f g : Nat → Nat → List (Nat × Nat) → BS → Bool × BS)
    (h1 : ∀ m pc l b, (m &&& av) = m → g m pc l b = f m pc l b)
    (h2 : ∀ m pc l b, (m &&& av) ≠ m → g m pc l b = (true, b)) :
    ∀ (l : List (Nat × Nat)) (b : BS), fcF av f l b = forCands g l b
  | [], b => by rw [forCands]; rfl
  | (m, pc) :: r, b => by
    have ih := fcF_eq av f g h1 h2 r
    rw [forCands]
    change cond (Nat.beq (m &&& av) m) (Prod.rec (motive := fun _ => Bool × BS)
      (fun ok b1 => cond ok (fcF av f r b1) (false, b1)) (f m pc ((m, pc) :: r) b)) (fcF av f r b) = _
    by_cases h : (m &&& av) = m
    · rw [h1 _ _ _ _ h, h, Nat.beq_refl]
      cases f m pc ((m, pc) :: r) b with
      | mk ok b1 => cases ok <;> simp [ih]
    · rw [h2 _ _ _ _ h, nbeqF h]
      simp [ih]

private def caF (w rn : Nat) (n : Nat) : Nat → Bool × Nat :=
  Nat.rec (motive := fun _ => Nat → Bool × Nat) (fun av => (true, av))
    (fun u ih av => cond (Nat.ble (Nat.land (Nat.shiftRight rn (Nat.mul u 4)) 15) w)
      (ih (cond (Nat.beq (Nat.land (Nat.shiftRight rn (Nat.mul u 4)) 15) 0) av (Nat.lor av (Nat.shiftLeft 1 u)))) (false, 0)) n

private lemma caF_eq (w rn : Nat) : ∀ (n av : Nat), caF w rn n av = com_calcAvail w rn n av
  | 0, av => by rw [com_calcAvail]; rfl
  | u + 1, av => by
    rw [com_calcAvail]
    change cond (Nat.ble (get4 rn u) w) (caF w rn u (cond (Nat.beq (get4 rn u) 0) av (av ||| (1 <<< u)))) (false, 0) = _
    generalize get4 rn u = x
    rw [caF_eq w rn u]
    by_cases h : x ≤ w
    · rw [Nat.ble_eq_true_of_le h]
      rcases Nat.eq_zero_or_pos x with rfl | h0
      · simp
      · have : Nat.beq x 0 = false := nbeqF (by omega)
        simp [this, h0, Nat.not_lt.mpr h]
    · have : Nat.ble x w = false := nbleF h
      simp [this, Nat.lt_of_not_le h]

private def dnF (m : Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun rn => rn)
    (fun u ih rn => cond (Nat.beq (Nat.land m (Nat.shiftLeft 1 u)) 0) (ih rn) (ih (set4 rn u (get4 rn u - 1)))) n

private lemma dnF_eq (m : Nat) : ∀ (n rn : Nat), dnF m n rn = com_decNeed n m rn
  | 0, rn => by rw [com_decNeed]; rfl
  | u + 1, rn => by
    rw [com_decNeed]
    change cond (Nat.beq (m &&& (1 <<< u)) 0) (dnF m u rn) (dnF m u (set4 rn u (get4 rn u - 1))) = _
    rw [dnF_eq m u, dnF_eq m u]
    by_cases h : (m &&& (1 <<< u)) = 0
    · rw [h]; simp
    · rw [nbeqF h]; simp [h]

private def dfsF (s nw adj5 deg54 : Nat) (e5 : List (Nat × Nat)) (auts : List Nat) (n : Nat) :
    List (Nat × Nat) → Nat → Nat → List Nat → BS → Bool × BS :=
  Nat.rec (motive := fun _ => List (Nat × Nat) → Nat → Nat → List Nat → BS → Bool × BS)
    (fun _ remTot _ revW b => cond (Nat.beq remTot 0) (checkWConfigFast s nw adj5 deg54 e5 auts revW.reverse b) (true, b))
    (fun remW ih cands remTot remNeed revW b =>
      cond (Nat.ble remTot (Nat.mul 4 (Nat.succ remW))) (cond (Nat.ble (Nat.mul 2 (Nat.succ remW)) remTot)
        (Prod.rec (motive := fun _ => Bool × BS) (fun ok av => cond ok
          (fcF av (fun m pc tail b1 =>
            cond (Nat.ble pc remTot) (cond (Nat.ble (Nat.sub remTot pc) (Nat.mul 4 remW)) (cond (Nat.ble (Nat.mul 2 remW) (Nat.sub remTot pc))
              (ih tail (Nat.sub remTot pc) (dnF m s remNeed) (m :: revW) b1) (true, b1)) (true, b1)) (true, b1)) cands b)
          (true, b)) (caF (Nat.succ remW) remNeed s 0)) (true, b)) (true, b)) n

private lemma cble {α : Type} (a b : Nat) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, if_pos h]; rfl
  · rw [nbleF h, if_neg h]; rfl

private lemma dfsF_eq (s nw adj5 deg54 : Nat) (e5 : List (Nat × Nat)) (auts : List Nat) :
    ∀ (n : Nat) (cands : List (Nat × Nat)) (remTot remNeed : Nat) (revW : List Nat) (b : BS),
      dfsF s nw adj5 deg54 e5 auts n cands remTot remNeed revW b = com_dfsW s nw adj5 deg54 e5 auts n cands remTot remNeed revW b
  | 0, cands, remTot, remNeed, revW, b => by
    rw [com_dfsW]
    change cond (Nat.beq remTot 0) _ _ = _
    by_cases h : remTot = 0
    · rw [h]; rfl
    · rw [nbeqF h]; simp [h]
  | remW + 1, cands, remTot, remNeed, revW, b => by
    rw [com_dfsW]
    change cond (Nat.ble remTot (4 * (remW + 1))) (cond (Nat.ble (2 * (remW + 1)) remTot)
        (Prod.rec (motive := fun _ => Bool × BS) (fun ok av => cond ok
          (fcF av (fun m pc tail b1 =>
            cond (Nat.ble pc remTot) (cond (Nat.ble (remTot - pc) (4 * remW)) (cond (Nat.ble (2 * remW) (remTot - pc))
              (dfsF s nw adj5 deg54 e5 auts remW tail (remTot - pc) (dnF m s remNeed) (m :: revW) b1) (true, b1)) (true, b1)) (true, b1)) cands b)
          (true, b)) (caF (remW + 1) remNeed s 0)) (true, b)) (true, b) = _
    rw [caF_eq]
    simp only [cble, dnF_eq, dfsF_eq s nw adj5 deg54 e5 auts remW]
    by_cases h1 : remTot ≤ 4 * (remW + 1)
    · by_cases h2 : 2 * (remW + 1) ≤ remTot
      · rw [if_pos h1, if_pos h2, if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
        cases com_calcAvail (remW + 1) remNeed s 0 with
        | mk ok av =>
          cases ok with
          | false => rfl
          | true =>
            simp only [cond_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine fcF_eq av _ _ (fun m pc l b h => ?_) (fun m pc l b h => ?_) cands b
            · by_cases h3 : pc ≤ remTot
              · by_cases h4 : remTot - pc ≤ 4 * remW
                · by_cases h5 : 2 * remW ≤ remTot - pc
                  · rw [if_pos h3, if_pos h4, if_pos h5, if_neg (by simp [h]; omega)]
                  · rw [if_pos h3, if_pos h4, if_neg h5, if_pos (by simp [h]; omega)]
                · rw [if_pos h3, if_neg h4, if_pos (by simp [h]; omega)]
              · rw [if_neg h3, if_pos (by simp [h]; omega)]
            · rw [if_pos (by simp [h])]
      · rw [if_pos h1, if_neg h2, if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    · rw [if_neg h1, if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]

private def oneF (s nw adj5 m0 : Nat) (auts : List Nat) (ws : List Nat) : Bool :=
  let (deg54, need0, tot0) := com_initDeg adj5 s 0 0 0
  let e5 := edgesOfAdj adj5 s
  let allMasks := (buildValidMasks s nw deg54 (com_calcAvail0 need0 s 0)).dropWhile (fun (m, _) => m > m0)
  (dfsF s nw adj5 deg54 e5 auts (nw - 1) allMasks (tot0 - popc12 m0) (com_decNeed s m0 need0) [m0] (mkBS ws)).1

private lemma oneF_eq (s nw adj5 m0 : Nat) (auts ws : List Nat) : oneF s nw adj5 m0 auts ws = checkOneM0 s nw adj5 m0 auts ws := by
  unfold oneF checkOneM0; simp only [dfsF_eq]

private def batF (cid : Nat) (ts : List (Nat × Nat × List Nat)) : Bool :=
  let (s, _, _, adj5, auts) := getCanonH5 cid
  ts.all fun (nw, m0, ws) => oneF s nw adj5 m0 auts ws

private lemma batF_sound {cid : Nat} {ts : List (Nat × Nat × List Nat)} (h : batF cid ts = true) : checkBatch cid ts = true := by
  unfold batF at h; unfold checkBatch; simpa only [oneF_eq] using h

private def p_8_0_0 : List (Nat × Nat × List Nat) := [(5,120,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(5,116,[0x4083060c183060c,0x40810204081020,0x60c183020408102,0x60c183060c1830,0x10204183060c183,0x83060c183060408,0x181060c18302040,0x41830604083020c,0xc1810204081020,0x604183060c18306,0x604183020c0830,0xc083]),(5,114,[0x102000810200,0x810204080000,0x81000000000,0x0,0x102040000200000,0x810204081020408,0x81020408102040,0x8102040810204,0x810204000020,0x204000000000102,0x408002040810,0x4080])]
set_option maxHeartbeats 0 in
private lemma s_8_0_0 : checkBatch 8 p_8_0_0 = true := batF_sound (by decide +kernel)
private def p_8_0_1 : List (Nat × Nat × List Nat) := [(5,113,[0xbc7354995449c80,0x45e6d2ab039d48e,0x1f96a21d3b327e7,0x86a3fb20100dc3,0xcb1ba5288cc464,0x76c2e41b3,0xfd55938412ca480,0xe719c5211fd8c4,0xf6797e3399327e7,0xf376bf70643b770,0x7664a714a03ab04,0xe85ab590ede6a62,0x116fc23f04,0x0,0xc14782c24248000,0x68000000008b7b5,0x614eb8e67405504,0xe8425c5ba8e4000,0x304b3372dcc6322,0xffd989cd98c5011,0xdbfd147b1fc5a90,0x12b2ae5ced00657,0x3df9cc5df60d10d,0x7aed2ff4078b68c,0xe3a80f846922e77,0xe652dd72d1f5962,0xa825aaae1026b19,0x19654d6be52b926,0xbc56153ce425a96,0x2375be36b0a1b1f,0xd81f048c296585f,0x5b5e1dee5ca52c1,0x3a0412a398bbf06,0x2e2dd47280feebc,0x34e2f2631917421,0xd917c876f3a21e2,0xf87d405372f8270,0xe7ac2e6d33d492c,0xd64fb109b99d066,0xa824136c8681655,0xff44c4609fb6034,0xd884dcce83373d2,0x4738a3c641beb27,0xc52f9849b4f5017,0x231a42b5e8b901,0x10713e6795950a9,0x110ee77a5fa53f5,0x88ada01ce0a7cca,0x28f565387bc0ded,0x4039da00cafb7fa,0xcac3063bd7132e,0x460defb2494252b,0x4b9680000000059,0x55d738295349014,0x1b77a7f030d5681,0x56542ff04ef5960,0x766f8af7b123777,0x4bf09eb713db48b,0x5055f5dd9f11959,0xa44b6be48000dd9,0x1880d69b38e85de,0x71a792c329d8545,0xb2a01bb2a3245c5,0xe586536381811a3,0x60526184ebcd031,0xec8bcd85e3ba000,0xc4caef305bb21,0x44901c])]
set_option maxHeartbeats 0 in
private lemma s_8_0_1 : checkBatch 8 p_8_0_1 = true := batF_sound (by decide +kernel)
private def p_8_0_2 : List (Nat × Nat × List Nat) := [(5,112,[0xc09f896961be71,0xd3601000000c008,0x80ab077a60e,0x8730362c23c2102,0x83857d650863868,0x57d650842203ddb,0x92e140a03ddb838,0x2005c5a293068,0xf50a21808380292,0xa04fbae88b90144,0xe0])]
set_option maxHeartbeats 0 in
private lemma s_8_0_2 : checkBatch 8 p_8_0_2 = true := batF_sound (by decide +kernel)
private def p_8_0_3 : List (Nat × Nat × List Nat) := [(5,108,[0x60c0030600,0x3000c183060,0x0,0x0,0x0,0x0,0xc18200000,0x0,0x0,0x0,0x0,0x102040830000000,0x810204081020408,0x81020408102040,0x408102040810204,0x2f7a30204081020,0xc55ccfd7877afce,0x64075a765619da0,0x60c183060c1830,0x3060c183060c183,0x83060c183060c18,0x183060c183060c1,0xd1d6eeb5083060c,0x407c17241236aad,0xcbe2110ed456aa1,0x8011c2bbf10e6db,0xc1,0xc083060c1810204,0x40810200181060,0xf60220020408000,0x99b5ce7c2bae766,0xa0b982f05c857f2,0xc5c9d1d4669fae8,0x120b1711c6a0000,0xa3ab1d18320e432,0xa89010ba9381758,0x87491d364cb8d,0x0,0xeb8a00000000000,0xa1210eb9dcbe241,0xcc24a150f8b6a23,0x1fd8ac458405955,0xe3dba7ed334247,0x21f06bb3464a023,0x40830228130142,0x90dd12aa59c6042,0x10883514b060b0c,0xa03150583f96192,0x67e1bd67cb1c2f1,0xa0a411a1238ff34,0x408021f5412e7a,0x204080000008002,0x180060c1800,0xc180060c180,0x0,0x80000000000000,0xc18102040810204,0xc183060c183060,0x183000c08002,0x60418302000000,0x60c0030200083,0x800204081000000,0x183060000000040,0x600183000c,0xc0800000180000,0xc08306,0x60408100000000,0x1060c0830604183,0x18])]
set_option maxHeartbeats 0 in
private lemma s_8_0_3 : checkBatch 8 p_8_0_3 = true := batF_sound (by decide +kernel)
private def p_8_0_4 : List (Nat × Nat × List Nat) := [(5,106,[0x0,0x0,0x0,0x0,0x0,0x0,0x80000000000000,0x408000000810204,0x40810200081020,0x20408000,0x20408102040000,0x1,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_8_0_4 : checkBatch 8 p_8_0_4 = true := batF_sound (by decide +kernel)
private def p_8_0_5 : List (Nat × Nat × List Nat) := [(5,105,[0x20408,0x1000000000000,0x3a50494c0000000,0x52318c1b574976f,0xaa8c593309cc0a8,0x183b9761c66707c,0x1a2ccceaa728843,0xd467d353c608818,0x5511a13109c2973,0x4dbba21105c8744,0x60c1101db9fde2,0x306081020408102,0x30608183060c18,0x1020408102040c1,0xae256c1c5a20408,0x6e7a39d85ce96c1,0xefa208eb9cf8201,0xd98e258bb4a8339,0xe1d18c32a09cb24,0x189310c6dcf00c5,0x30fff05fddfbc7d,0xf10152ff8e8c189,0x1bcd9cc8813aded,0x2040880de10b80,0x102040810204081,0x55a4556d1020408,0x413252ae74b6bf0,0xfa707610a25325f,0xc8f6cfc76d67bb4,0xc3d594df92a8644,0xe2e73b289a3b1c2,0x1cb599a68a4ee26,0xbadd4a76ed92823,0x51c6db6811862ee,0x1e38e94aabb53b2,0xd4c2006036d1dce,0xff500c490251ae5,0xaee161921bb6fda,0x23ab298f6f3778b,0xb50159797eb8f23,0x30c9b5c09687a16,0x3effebf27596c44,0x17304d9890c2c49,0x60c000000c2794,0x60c183000c183,0x3060c00,0x183060c18306000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_8_0_5 : checkBatch 8 p_8_0_5 = true := batF_sound (by decide +kernel)
private def p_8_0_6 : List (Nat × Nat × List Nat) := [(5,104,[0xaaf06c1f3d2001,0x102040810204088,0xec7ce5081020408,0x60c183b52c4b1fd,0x60c183060c1830,0x3,0x0,0x0,0x0,0x0]),(5,102,[0x408102040810204,0xbd1c45f51081020,0x8d420409280ed51,0x907da4dc0b16ce,0x93fa9b9f247ca0e,0xe45092c0b795a15,0x8b2050fdf334722,0xb6946dc840810b8,0x79aa920e6f9c47,0x5e4cb06deeb00ac,0xd2c5653c9ee63f9,0xfcc4902480fc16d,0x420e6f9c47c2802,0xfaa12c3a9010008,0xc29e3aa1fc49d93,0xa8c747c08108b29,0x6c76eb4ae5ad73,0x1ad75e05653caa0,0xfb14425dd75b961,0x10253f7d3412952,0xfbbb742f691e108,0x42a249bb66e22e3,0xde0111130356527,0x20408102202b26,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x810])]
set_option maxHeartbeats 0 in
private lemma s_8_0_6 : checkBatch 8 p_8_0_6 = true := batF_sound (by decide +kernel)
private def p_8_0_7 : List (Nat × Nat × List Nat) := [(5,101,[0xdda13f63ea3060c,0x1260979d653199f,0xae6224655bc0ae1,0x8cd0b9d6fe0ca04,0x8c738c3613b91d,0x8100e51f8ed01e6,0x293b59766719c25,0x4f65b71235229b1,0x97f23060c18318b,0xbb61027839bce46,0x4de0bec77b1d062,0xd35e04617b0b4c,0x75bfaa2a3c9708d,0x7b118392c3252ae,0x4207b33fe80f49c,0xd5151e4b846c081,0x91084a31d973adf,0xed6c6d2da5c98f9,0x3a45c536531e8be,0xc41794b9d8afa55,0xccba55081f3ee67,0x172b02071d07019,0xe1610e35bfef2aa,0xed5bc081a8771eb,0x894817c23508bad,0xe89739dc9e32325,0x2af3fa8a0d1d3b7,0x7d212b599cb5625,0xf4aa748b8a6d774,0xff79550b9573b15,0xa8a0d1d3b0871ad,0x88dbe2c6252af3f,0xa89360c08226285,0x6e5f580fee3ddf9,0xc54b6e59f81d1d5,0x5c483dfbb7c049d,0xac21c9d6fae719f,0x85f205fcbd932cd,0xb8270064255b615,0xc8dfca0a01510a3,0xecb6e246a453617,0x7f282805442b169,0x38f91f07e985f23,0xf06e6bc2a5c4590,0xfa2573d60362431,0x98e29e97fa4c349,0xc12543a7e3931f,0x7f0b01b68d56e1a,0x716174496f3c78c,0x97f8f026908380,0x5949bc405a2b003,0xde8da9863c3fddd,0x2f7c39bdb94ed28,0x8e0162de7112565,0x9511ea9f4f2aafe,0x15a55916a17f3aa,0x65b2972028e3396,0x3def6a451c775ff,0x62f996c4a3e5654,0x4c2f176a8968374,0xc191fbeb6df230,0x60c183060c18306,0x60c183060c1830,0x3060c183060c183,0x83060c183060c18,0x183060c183060c1,0xc183060c183060c,0xc183060c183060,0x724aee8988c3546,0xa4ae54df29eec1b,0xc4842ac7f8593f9,0xaa18157c330bbc4,0xc78b3b075cda903,0x91ee0bae052909f,0x6674056d2a26598,0x2ca5afe67868883,0x6305cd3521dfe36,0x44b9d6ebcfa1a66,0x1befd91ef7a45bd,0xb93fa6542c8ca99,0xecd7c5a90b80e9a,0x297907a3282af5c,0x4e906af5af84e05,0x5931834b615c9e,0xaeb1be6d6b84999,0xee64a4b85653ca9,0x5b05b02dbe8b43d,0x638b697f33ddb2e,0x7c32b1f7e0bfcc5,0x4816385e01559b0,0xdcb694c830bbfe6,0xd5c9e64c182d202,0x84141ebaf93ea26,0xeb75e7aafdcfddb,0x29bb9f34e27575c,0x1a16543e7a0e05,0x8e1f69ea6dd5c9d,0x9f002971031f7df,0x54078ce05727edd,0x199fc98ae4fdbc9,0xf6bcad6d2a03a5d,0x8b98b8413fd74c6,0xc226ae247a9be53,0x2ed5c48bdbe3693,0x9b23f09cf5f01d3,0xda55c1445f6697a,0x4a621035ba74d4a,0x5044cb5b6703f5b,0xa55a1e0dd850e10,0x81add3a6a5bc17,0x495a7f86aada531,0xfe0e00f66bbb643,0x5edeaa2b6956e3a,0x16d8bd6d2ad581e,0xd33cb8413f2f195,0x72f5b4a5f55a654,0x16de0a8c880337d,0x1c2b2570655ae04,0x53f2cdb5c072c69,0x26e217240d501a3,0x359556111dad057,0x2666eaea1d40b69,0xd116cf9570db12a,0x687837614364792,0x521ae6e76f05e95,0xdfbaad8e15ae794,0xb360b1b7356ce1b,0x683c2b93a0c3ec5,0x1a75bb38db7e20a,0x16d8961b10c6f85,0x5b23c9688b6855e,0x6e657ba3daa7e86,0x27ec92721cc85e3,0xfc87da2952e4457,0xfde9a8d9647eae4,0x5aeba70b801c209,0x164792])]
set_option maxHeartbeats 0 in
private lemma s_8_0_7 : checkBatch 8 p_8_0_7 = true := batF_sound (by decide +kernel)
private def p_8_0_8 : List (Nat × Nat × List Nat) := [(5,100,[0xba259ab98a0f145,0x8d24259ef441090,0xff59c42040880f7,0x9f38b0c905afad7,0x615619218b1f3ad,0x92fe75622901ac6,0x1726ddf422fddb4,0x9f2988d2f5a5da1,0xc1810204183224,0x60c181060c08106,0x60c18302040810,0x181060c083])]
set_option maxHeartbeats 0 in
private lemma s_8_0_8 : checkBatch 8 p_8_0_8 = true := batF_sound (by decide +kernel)
private def p_8_0_9 : List (Nat × Nat × List Nat) := [(5,99,[0xfb2b06df333ca84,0x3c90b9d205c5272,0x57be9420408879b,0x23cc907da86c2b4,0xb75841fe9f212b4,0xd31c6f335f18373,0xee0ca300bd69fa,0xe885c72f1ba9121,0x2d4210204081106,0x851c672c2b4ab2,0x8a38e63e1c75bc4,0x89414ec9217db5c,0xbc7e76a6c0643ad,0xb5ac8e0f9d30625,0x6ab824e8400122f,0x254680733cc2880,0x9e56d2ae1a9242f,0x101b68eadd9291,0x1ff674840000000,0x34515bef00f717c,0xd08da4276b9d67,0xada49d619143b5e,0x865885937097af1,0x1,0x0,0x810204081020000,0x243eb55dbc38840,0xf84d3e539f9739f,0xbbb555e8937dfbb,0x4dab5d415727a45,0xcba7ca4dfa436f1,0xad75055c96638d7,0xf37e90dbc536,0x44d5b48fe723901,0x4260e321f7e0331,0x6926f31c70f0367,0x49bc405a2af798b,0x342913b1de28459,0x91c8080079bf56a,0xf1d688408da47f3,0xb316ecb7e24408,0x401647d79af636e,0xd2f3a53037bb420,0x5dda8400000399b,0xaf5bf1f658c63ca,0x5ada52ebdff7696,0x2ef4268d43a0d99,0xf9f10728508cba1,0x4080306,0x204081020400000,0x816449702800810,0x5d132bddbf63833,0x70bed0183986a14,0x557ada54ada25b8,0x2ce0764f8f403,0x5ef7c8000000000,0x1a55abaf25ecb6b,0x2337ec7118a584c,0x56dce66570d5575,0xb695013610ec87f,0xd2a026c21d90fea,0x7989340087c95d6,0x88c49de543a6b83,0x36d6c07bd7e7008,0x429e9000005bf1b,0xad08b932d67291a,0xb801b87f930ba40,0xfd861d2f9ce2a82,0x20c581e94840002,0xa9fde72])]
set_option maxHeartbeats 0 in
private lemma s_8_0_9 : checkBatch 8 p_8_0_9 = true := batF_sound (by decide +kernel)
private def p_8_0_10 : List (Nat × Nat × List Nat) := [(5,98,[0x400000000010004,0x40010204081020,0x1020008002,0x2040810]),(5,97,[0x8256942c5c2dd05,0xaec69e70bc21003,0xc100000000027a9,0xa279cf4effa3872,0x705eda69d2b9b52,0x6d4f0f6ccbfbd54,0x4d6555f172be087,0xb6b3a1c7df5513d,0xff5a689eb8b6703,0xe59a6265476de1,0xc074054054f5e28,0xcf22a8e09595843,0x92801c12b14d47d,0x11c1451db42fb77,0x6218a2c8457da5b,0xbaffca441400001,0x5e167c5a8e0a063,0x429ff851dbe4412,0x175017157be859,0xb56702578dafe,0x2bb7fe53e71d95])]
set_option maxHeartbeats 0 in
private lemma s_8_0_10 : checkBatch 8 p_8_0_10 = true := batF_sound (by decide +kernel)
private def b_8_0 : List (Nat × Nat × List Nat) := p_8_0_0 ++ (p_8_0_1 ++ (p_8_0_2 ++ (p_8_0_3 ++ (p_8_0_4 ++ (p_8_0_5 ++ (p_8_0_6 ++ (p_8_0_7 ++ (p_8_0_8 ++ (p_8_0_9 ++ p_8_0_10)))))))))
private lemma t_8_0 : checkBatch 8 b_8_0 = true := cb_app s_8_0_0 (cb_app s_8_0_1 (cb_app s_8_0_2 (cb_app s_8_0_3 (cb_app s_8_0_4 (cb_app s_8_0_5 (cb_app s_8_0_6 (cb_app s_8_0_7 (cb_app s_8_0_8 (cb_app s_8_0_9 s_8_0_10)))))))))
private def k_8 : List (Nat × Nat) := [(5,120),(5,116),(5,114),(5,113),(5,112),(5,108),(5,106),(5,105),(5,104),(5,102),(5,101),(5,100),(5,99),(5,98),(5,97)]
set_option maxHeartbeats 0 in
private lemma te_8 : checkCidEmpty 8 k_8 = true := by decide +kernel
private lemma cov_8 : CidCovered 8 := by
  refine cidCovered_of_forall 8 k_8 (fun p hp => ?_) te_8
  have hkeq : k_8 = (b_8_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_8_0 hp

private def p_11_0_0 : List (Nat × Nat × List Nat) := [(4,120,[0x10204]),(4,116,[0xbcf7ec9c3a892d9,0xba9beaf7fb572d2,0x976e5cec257f3e4,0x0]),(4,114,[0x4041020404]),(4,113,[0x9f7e30f1e2e4c84,0xe265fd688d27914,0x781f62b7bf65212,0xd1b85b965b21150,0xf960]),(4,112,[0x10c1a2ced424489,0x0]),(4,108,[0x0]),(4,106,[0x0,0x0]),(4,105,[0x4,0x0]),(4,104,[0x0]),(4,102,[0x20408,0x0]),(4,101,[0xb95d461a004d498,0xe101ffa28d9c914,0xfa1f166c8c012a2,0x125,0x0]),(4,100,[0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_0 : checkBatch 11 p_11_0_0 = true := batF_sound (by decide +kernel)
private def p_11_0_1 : List (Nat × Nat × List Nat) := [(4,99,[0x87624cfd81aec84,0x693976c8e82a949,0x20408102040876,0x3a7aea8c2c88102,0xd5ef2018992f50f,0xdab9e7d332b27c3,0x525b443b24ece52,0xbc80626441d9744,0xc62ab64ac9f0f57,0x3b46a1a4,0x0,0x0]),(4,98,[0x20404]),(4,97,[0x8a3c37397c4ac84,0x160730226a2c91e,0x3d]),(4,92,[0x293ef3edb459f09,0xd32c8f865e56908,0x23]),(4,90,[0x8102040810204]),(4,89,[0x8102040810204]),(4,88,[0x204]),(4,86,[0x10204081020408]),(4,85,[0xa77cb52044f4b59,0x3b2e29230d79af2,0x2e17c1c122504e4,0xe6412d484695c4b,0x695d2771d972b93,0xfc56bd121eda52f,0x3d1228cba676256,0x9d16f44459d64af,0xc]),(4,84,[0x19308b3a127a079,0x32611674245cb12,0x0]),(4,83,[0xb39dd5c92fa1689,0x964204102040408,0x24bc25b6426f7e8,0x395181e16f45eaa,0x8ea7d98bfcaeab,0x763376691747889,0xed08f3257a0bdd2,0x6a93da254880811,0x57c185]),(4,82,[0x20404])]
set_option maxHeartbeats 0 in
private lemma s_11_0_1 : checkBatch 11 p_11_0_1 = true := batF_sound (by decide +kernel)
private def p_11_0_2 : List (Nat × Nat × List Nat) := [(4,81,[0x17efdbfb896c484,0xf7a2abe3f3df93b,0x7c]),(4,78,[0x763dffa2058fe49,0x102020410]),(4,77,[0xcd8e5afc57b8989,0x871b17c4448408,0x6924cc5fd493b1b,0xcc33]),(4,76,[0x76336b5d5cde5e9,0x0]),(4,75,[0x8b4d84840810204,0x686c8865b602c37,0x4a594b3fb284285,0x97e3032dab1]),(4,74,[0x8]),(4,73,[0x1e57f4f1e0d3ff9,0x0]),(5,120,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x408102040])]
set_option maxHeartbeats 0 in
private lemma s_11_0_2 : checkBatch 11 p_11_0_2 = true := batF_sound (by decide +kernel)
private def p_11_0_3 : List (Nat × Nat × List Nat) := [(5,116,[0xa3adf4d62220408,0x493c8c585a69e9,0xbec82a860bf644d,0xdeacc7217d9200,0xa9ffe8f62d33c2c,0xb74b28221f647d2,0x9ae2985fb229875,0x728443e5c9c58a,0xad36bf64530dfc8,0x7d617baa2b5d0e9,0x110fd91340f64e,0x10fd91496059784,0x86166f3d6cc4408,0xc03b81f40b432,0x382699b69997d92,0x816d79bb442a951,0x10204081021f2e4,0xc37719830ba6488,0x3243a2a69fe997e,0x4b941cc77fde2f5,0x9557cde97f905fa,0x90633f4692dcbee,0x2c5ab6685861659,0x386505cdad92fd7,0x6fe0a6151b85963,0x625010e0120bf5f,0xc6c3ee56f117eb2,0xda0f03fb3af147,0x64e46557221a68f,0xbc1a11021f49654,0x63982fba555f090,0xfb5b596338dae41,0x404417c109b2836,0x1cbec8091a8dccf,0x859f29caa6b9d5,0x42ee79c97972844,0x1db9eb9cd03a8bd,0x33cd82737826115,0x9c]),(5,114,[0x408204041020404,0x81010408102020,0x408081040410202,0x20408204080820,0x102040810204081,0x810204101020408,0x102040808102040,0x408102080820408,0x81020204081020,0x408102020408204,0x40810204081020,0x204081020408102,0x20408102040810,0x1])]
set_option maxHeartbeats 0 in
private lemma s_11_0_3 : checkBatch 11 p_11_0_3 = true := batF_sound (by decide +kernel)
private def p_11_0_4 : List (Nat × Nat × List Nat) := [(5,113,[0xd34d99111eea919,0x12c0fd9de420408,0x9379c7ce8b4cba6,0xe261bd1dd7ec8a5,0xc2ddc6ab2f75438,0x38a921a11fb1116,0x81183c5fb19cbe0,0x848a423ec90297c,0x15dcaa544ce219c,0x1484656e10f4ab2,0x8454a899c433909,0x7ed4adc75fbf3d0,0xd34bddd14ffeb41,0xfb066330a2e44e2,0xf3f1a9b62082211,0x4640371810811e1,0x1a7484412fd8b45,0xe0b174f65eea0b1,0x173d50423de9139,0x7aedbeb3db90846,0xb6a6517d4695d79,0x20408cf55f8d1c,0x102040810204081,0x8d1684081020408,0x44cd7ec4c2f57fe,0x899afd8988c28be,0x8825fb13118517c,0xa423dd416234e90,0x22cf84497bd0a4b,0x20408102040810,0x451a1c013c84081,0x4aa0076b4969967,0x9b52b610faf7aa8,0x36b176da45f7776,0x444108102272721,0x1102fd2880f788e,0x6ff5fa4b74df028,0x63099ea1ea8e979,0xda17ea7ae48598f,0x408a9488351f7cf,0xcb9b149c14b7420,0x9785d5255696b4c,0x19a07ab841c1699,0xb5a9c5f12ad2fbd,0xcb2bcf39b065a69,0x31ee3253d38be92,0x29b497e90916969,0x595e79cd832cf6f,0xf2ff5b13225f496,0x5952972df0bd4bd,0x5260a783417de6e,0xbb4121fabdb7b,0xca94b96f85ea60b,0x30f7daf5ebef372,0x9b9a0ea4966a816,0x8442242a2fa61cb,0x6e683a92598f223,0xc3f9565cbe9872e,0x8d7e7af12ec17c0,0x4ffb95fafb23397,0x6538edc5a499dc1,0x7ed85d0b3d9d57e,0xbbc40b17de25b22,0xd8adf62a889f88f,0x8744eb5278668cb,0x1b57a8bef3f6229,0x26da417de2b8374,0xd68c929b5850222,0x12aa44bb28969b5,0xeba58be0921fa2b,0x67357c4c9e])]
set_option maxHeartbeats 0 in
private lemma s_11_0_4 : checkBatch 11 p_11_0_4 = true := batF_sound (by decide +kernel)
private def p_11_0_5 : List (Nat × Nat × List Nat) := [(5,112,[0xd32e4c64bac9551,0x20404102040408,0x147859a7ec42041,0x6a618f5840bf62d,0xef05155bb17a9b0,0xb3b14cf108f7a60,0x60173a22cb320db,0xe02bf805fae5897,0x3d2384232c6711e,0x32f38be5c77a4a4,0x166c17d46929144,0x20408a88aa7d35b,0x130beaf40e49a10,0x891922fa32211fb,0x8102040811fb16,0x408102040810204,0x40810208102020,0x497e2535d69b442,0xda68b037cff7cbf,0x95a40b0c704f17d,0xa496bc62105629c,0xd2b72f480a345ed,0x367b9710810224f,0x9aee222f81793da,0x9b27a117c9d6077,0x3c221a6945d67b4,0x6c5f76dbfd46c85,0x442f93dfa4d1c9b,0xbec8133e2ca7684,0x5f3e4c679b36c66,0x8e4580bccf04408,0xbfc28c09380beb3,0x6fa1def41e14939,0x365f444081093f5,0xe23d0bec4dcb7f7,0x72d0172f923903d,0x318267a1157447,0x62335e1cf7cc748,0x160bef145981e9,0x88884e0238ecc31,0x41190e1e7048736,0xe3eb0ac5f4530]),(5,108,[0x3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(5,106,[0x2040810204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_5 : checkBatch 11 p_11_0_5 = true := batF_sound (by decide +kernel)
private def p_11_0_6 : List (Nat × Nat × List Nat) := [(5,105,[0x408102040810204,0x81020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(5,104,[0x408102040810204,0x81020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(5,102,[0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x408102,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_6 : checkBatch 11 p_11_0_6 = true := batF_sound (by decide +kernel)
private def p_11_0_7 : List (Nat × Nat × List Nat) := [(5,101,[0xd33de4b99d46ad1,0xfb21f3dc0c12002,0xec8fa5a31fe6f05,0x992e3c3d0c30e0b,0x4349e4aa260c186,0x8dd398665a66df1,0x72b71a8ebf61fe6,0xef6fc0217baa2aa,0x2cf04cc2fd7fcfe,0x59e09985fb21fc6,0x13060c3f643f8c,0x82d3290cd837ccb,0x85f647d2d18ff34,0x62f9f88becb461b,0xf6a5c37edd6c844,0x9a5f99123edad8b,0xd8346e9494ece16,0x9d39832dffe118f,0x60c183060c18f0f,0xa3503ec480c1830,0x607c7b8bf5ff3b7,0x1935b4d7ec1a429,0x65e7920d31393ca,0xab82fa4abb36b4,0x16585fb52e4925e,0x6758b4d2fd22efe,0x696943268dc,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_7 : checkBatch 11 p_11_0_7 = true := batF_sound (by decide +kernel)
private def p_11_0_8 : List (Nat × Nat × List Nat) := [(5,100,[0xd33c0b738cce229,0xf647dddc2516522,0x40810204081021,0xd0acbe77dc21102,0x68a3d521a162d33,0x2d6ffbc90e05fb1,0x9ac1a5dc520bdd4,0x542115e34c17ec5,0x36d43ec1d22fb1c,0xaf247595885f792,0x407c40f808bef42,0xd92ec689a965990,0xd9f9b74242fbc0f,0x51ef44623196337,0x3fe44ac5f2e3bd2,0xd138958bea34991,0x102040854455456,0xfd52dcc89df8a19,0xeea766089dfc192,0xef42d9ff621a5c5,0x7aafe7685434a8b,0x750475af6b76e96,0x3c7a58ee6d482f,0x15,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_8 : checkBatch 11 p_11_0_8 = true := batF_sound (by decide +kernel)
private def p_11_0_9 : List (Nat × Nat × List Nat) := [(5,99,[0xd325c94d9f2ad51,0x994b5a622020408,0xd6d12105fb21fd1,0x97e4628be5c8ec6,0xd3e28847ebfe824,0x202087ec87dda01,0x95b75e0420f02f2,0xa2ab414f0627211,0x40810204081152,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x810102040810204,0x81020408102040,0x9e5d22040810204,0x87565fb4f67db7c,0xc340bf672fbb4d2,0x86817ed49d4c30c,0x77e2fda93a98619,0x8c45a64b95752dd,0xe90bf4b222ac334,0xcfd7e9644566551,0xcfa67ac35997ee3,0xf75a664ea936aef,0x58b4c4065ee60ee,0x3d7de8b42f8ef4a,0x2d3101a300b069,0xb5f647d65d92ec8,0xb49985c6e1558c,0x167b77c0605271c,0xfb23eb2ec97640,0xd7d5d977bf88311,0xe97a8194607d22f,0x52c3928a185025e,0xcd718df94d4443f,0x5da1a1102043f62,0x6f4222f7a290828,0x5a2e05f384bbe96,0xad158a7250dc302,0x340817e25f0ab68,0x60c5ae6b272fada,0x85a21a617801e2c,0x705f77452222d23,0x442cc84a8eb0da4,0xbec7134a3f41b90,0x5f3ef5117793446,0x7452b2c59224408,0x30271335b8cbe98,0x3c5e669f76114f0,0x30bb31ca108fda9,0x81020408fda5c4,0x9dea64ec9873c88,0xcd03d5c20e08869,0x89d52ad1b5d7de8,0x3c8595a907ae663,0x33166d76221a68f,0x1f7a331,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_9 : checkBatch 11 p_11_0_9 = true := batF_sound (by decide +kernel)
private def p_11_0_10 : List (Nat × Nat × List Nat) := [(5,98,[0x810104081010208,0x40810204081040,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x102040808102040,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x810208082040410,0x102040808102040,0x410204081020408,0x81020404081040,0x4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_10 : checkBatch 11 p_11_0_10 = true := batF_sound (by decide +kernel)
private def p_11_0_11 : List (Nat × Nat × List Nat) := [(5,97,[0xd32e3d121fe8831,0x66cc504b30c8408,0x4cf6f8ac5e17ec3,0x28800453f62fb1c,0xb0aaea8c211f792,0x5ab8bef85966425,0xc4d882b8bef0467,0x40810204658ce4c,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x8c4204081020408,0x20b4cd2a084d961,0xf17ed473dcba0c9,0x22f52db9b25e869,0x85fae42da2470f1,0xbf62cd60d1e3d6,0x17ec59ac1a3c7ad,0x2f74c84dae7525e,0x5f2d8fe8be9b0b8,0x97cbae2b6f89a68,0x7ac23b1420ae680,0xf79e408ce52768d,0x9a7fc987e045af2,0xde8d052742b8285,0xb7237bcd5121c0b,0x2f61065307cf197,0x2d3da9f163cc02d,0xeaaff69530c425f,0x909501bba75a8be,0x69ed4f8b1e60159,0xd54ba741ce342f9,0x9da2ad6572e75f2,0x5d782aa29540acf,0x1ee274f9d897a8,0x75e0aa8a5502cba,0xda3e14921ec5ea1,0x315afc666008a8e,0xec8f2646017ed4,0xb18fb961bc2d34f,0x3f97eb8bb75ef55,0x1def5e3f9cbdeab,0xe08343c1e965996,0x38ab4d9a2d2f8d,0x6504b81345eb198,0x672765840bec8cf,0x55c08c47168f041,0xae0f7b78232b3d1,0xef6be9745f63201,0x337ffd48bef1958,0xa2e3621d7ce109d,0x954f8c82cd49f73,0xca8a6835ee5085c,0xa85cf38acac9666,0xf9021d17ddc8f28,0x4868782bcde182e,0xe94f175f626e774,0x7435608a777c93a,0x34c4214e48ce2ae,0xf63108fda0b5a65,0x8c02fd9d116af1c,0xb905a69e1d91e4c,0xf423e71d8bea01d,0x219ea60cb320a18,0x2d2908102040810,0x1e02d2fdb263467,0xe45f2df91a8493,0x3ebe5aec3a05f8,0x39159edd77f2a6d,0x322f96bb0e817e0,0xd85eae78a73be26,0xd6a70f8afff86a5,0x917dd7e0a0df3eb,0xd2f573c539df131,0x84cdfef319940d7,0x80cacf41ede4c60,0xf91a0ab4b812010,0x956babb5108f583,0x30366e162cd4b5a,0x9caa17c5e88dbb,0x204081022f374a8,0x1fbc35048040810,0x22dbc76be59d501,0xc5c481067b13d95,0x718be0a0004da1d,0x6515e65fa528243,0xcda9c3bbdd92b58,0x2c5f786032996bb,0x480a78c9a4cda29,0xb9403b82a61dec4,0x7ce3a840908f078,0xd4c46dfc9803e84,0xbe0d04421020433,0xff8a8bc5f63a0af,0x4c38700bec5fb59,0xf3250515e665fa5,0x3a8c94229e386a3,0x125d8768c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_11 : checkBatch 11 p_11_0_11 = true := batF_sound (by decide +kernel)
private def p_11_0_12 : List (Nat × Nat × List Nat) := [(5,96,[0xb7489240a78d884,0xb1850d99962ed7c,0x172be1a08ba3afb,0x408102040811e0,0x204081020408102,0x20408102040810,0x204081020408081,0x1413a1222040810,0x5cf66a85f63201a,0xbf3df16bef1958d,0x5cdd7e17bd2c3cf,0x86b76229c9730a4,0x42f3075ee5085bc,0x55fe30bdbf50bfe,0x95735d7ce01666f,0x865d9a5ed017448,0x73b5b5edc67b436,0x3241097b2f27b4b,0x8ca8d49e12989a8,0x5a07afbb0f8a65e,0x5d735e015fc5666,0xf9e69764e47146f,0x2082ec7907366e,0x38000b49f60ee22,0x2f50ad4907f211f,0x7fdd07d98434655,0x86770b9a8bd11,0x20408102045edb,0x43564c79a888081,0x90455738717cb6a,0xcaa25c8810be7a7,0xed0f9d7c132139f,0x332482674b135b7,0x6689459d145db5d,0x91310beec98ce6d,0xf8c88663c0698aa,0x4085408347be961,0x440810204040810,0xbe4c01339ba25d0,0x78049f9abec78e6,0x2e2433227210204,0x6246c5adb5f04c5,0xb9836d16e99d2bc,0xe67196a312f653e,0xcd3af1102ce85ad,0x251d602111b1191,0x880b3057ce0959b,0x2bda97977,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_11_0_12 : checkBatch 11 p_11_0_12 = true := batF_sound (by decide +kernel)
private def p_11_0_13 : List (Nat × Nat × List Nat) := [(5,92,[0x4d03d9850e44408,0xc03cb1f48bf64,0xe5da6c305117d92,0x4081020408fb23,0x204101020408102,0x50c1d5842040810,0x523e70bf6a446a,0x8102047d21bee2,0x900b1afd19c6084,0xb7a1fbd9842047d,0xcaf9fd8443f5ff3,0x21102043f65f870,0x12d0ca185b7acfe,0x5f496546ab6831,0x42f9f95def98980,0x2895c6c44081020,0xbce57b8bf497283,0x4fbc2a17dd2aaf9,0xb4ea1e232b6a900,0xd2bc6c5f78220ae,0xcc92a6b34df82d5,0xa666117e5b8f9b9,0xd30fa2f147c6beb,0x40811fad126f65,0xc8091b4810ab444,0x990628dd2d30ebe,0xbfbc0907dcefd2f,0x934db83ad3110fc,0x8102020410941d,0xfa5c421c1f04844,0xc1cd10e4210233,0xf5ceb33005f51a6,0x8f54254b88a8edc,0x6c38314f1191d36,0x783a4f108261945,0x446b5029c33cd82,0x194ce4b76])]
set_option maxHeartbeats 0 in
private lemma s_11_0_13 : checkBatch 11 p_11_0_13 = true := batF_sound (by decide +kernel)
private def b_11_0 : List (Nat × Nat × List Nat) := p_11_0_0 ++ (p_11_0_1 ++ (p_11_0_2 ++ (p_11_0_3 ++ (p_11_0_4 ++ (p_11_0_5 ++ (p_11_0_6 ++ (p_11_0_7 ++ (p_11_0_8 ++ (p_11_0_9 ++ (p_11_0_10 ++ (p_11_0_11 ++ (p_11_0_12 ++ p_11_0_13))))))))))))
private lemma t_11_0 : checkBatch 11 b_11_0 = true := cb_app s_11_0_0 (cb_app s_11_0_1 (cb_app s_11_0_2 (cb_app s_11_0_3 (cb_app s_11_0_4 (cb_app s_11_0_5 (cb_app s_11_0_6 (cb_app s_11_0_7 (cb_app s_11_0_8 (cb_app s_11_0_9 (cb_app s_11_0_10 (cb_app s_11_0_11 (cb_app s_11_0_12 s_11_0_13))))))))))))
private def p_11_1_0 : List (Nat × Nat × List Nat) := [(5,90,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x2040810204081]),(5,89,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x2040810204081]),(5,88,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x8102040810204])]
set_option maxHeartbeats 0 in
private lemma s_11_1_0 : checkBatch 11 p_11_1_0 = true := batF_sound (by decide +kernel)
private def p_11_1_1 : List (Nat × Nat × List Nat) := [(5,86,[0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x4081020408102])]
set_option maxHeartbeats 0 in
private lemma s_11_1_1 : checkBatch 11 p_11_1_1 = true := batF_sound (by decide +kernel)
private def p_11_1_2 : List (Nat × Nat × List Nat) := [(5,85,[0xd33dcfc2d7fefd1,0xfb3048d201be002,0xf60d148abab6d85,0xebfe10997cc218b,0xd983576935d6217,0xb306aed26bac42f,0x60ca2d40b1e3c5f,0x255d9b5a342c4bf,0x5133857d340097d,0xfb8e88f7a3232a9,0x2aecdad1a1625a5,0x899c2be9a004be9,0x835d0c5124d154a,0x7c42973060c2fd9,0xd214b03da605a69,0x43268dc53d0bf60,0xf8d4dac70316969,0x8292afeb562f0f9,0x3fc5ece5945fb2f,0x4d2f294b30bec71,0xd2404bb2317e5d8,0x301c12d142fbd0a,0x6a69f17644656d3,0x6e3eb57eebf5cb1,0x9610871ed669bef,0x1523fb9dafda17f,0x2a47f73b5fad408,0xab3e2620bf5a810,0x111de6c1699b9af,0x223ba802fd2c8a7,0x6a210285fa5914e,0xbbde308a7272f28,0xceefcf17ec19afe,0x9ddf9e2fd7fbc09,0xf10dc35faff7813,0x494a2eb4c4de8d6,0xfdb8217e5ffdfe9,0x48b322fd2c6c40d,0x204905393979436,0xfdb8bf60d21e00,0x1fb717ed2f5f3f2,0x8b312fda5ebe7e4,0x3c425f8a7686f2c,0xa1f6be92cb2c8ce,0x40a16989bd00ac9,0x40a29c9cbca1a88,0xddb5f647d2d188d,0xcc8b4586354a62e,0x8214e4e5e50d922,0xfa2fd2c6c40dfdb,0x2259e3095976033,0x848a90ca7c4ee69,0x517d25965919c78,0x12fb23e968c46a0,0x34548653e277349,0x4bead7cece36257,0x97d59da9406b8ec,0xaa94b6f038691db,0x5f974777d13f3a5,0xbef372cb4efd26c,0x659909765c35ee0,0xfb9e686fb3b8e91,0xe1e46e70c879da2,0xf65c3e9a66cb2c5,0xebe3e5a06292f0b,0xd7c7cb40c525e17,0x4962040bc6c1c2f,0xa9cf0ba77449a5f,0x999eb72d753ecbe,0xba3bbe89f9d2d2f,0x5e2db9f0448dafc,0x50df046253945f7,0x5f0ac4cc4d80a72,0x22e3d8a0f1317e2,0xda8447df0cdabe7,0x88ae2f586af5fac,0xe5969dfa4d8bf2e,0x57278eeccd7de6,0x696ecc5cd52f9bd,0x21fed12e3f5facd,0x51ed24346beebf,0x31056b60dd735b5,0x3c15bb1c22fd689,0xcf21b441a528390,0x409fd926897cb41,0x9e90b6f397eb964,0x110ca46e2fa61cb,0x65f4d4d45392126,0x72c90218beb38cf,0x228391416783f6b,0xa19dcf72be1b74a,0x2dcac5a4ad9b242,0x485b79cb4956518,0xeefbd697d30e5cf,0xfa6a6a2b3d752ee,0xbbef5a5f59c67b2,0xf60d84acf5d4bbb,0xcee7b9337fc7a70,0x3e85e256cd92150,0xe8c045a6627c956,0x3e798bf14005630,0x4e2317dddd7d501,0x8fa0267ac044bfe,0x53645f64672f77f,0x5908bec8cd0e0fc,0xaed12f997591e39,0x1802fa436cb67e9,0x8305a63a2ca92e3,0xa48a7253a39aad9,0x87168b5b13628fb,0x9429c94e8e6a825,0x284be3543c8198c,0x388c0c7fe0efc33,0xfd7de6c791734ce,0xc2fbaf9556fc37d,0x85e2975302688a8,0xbee76b918b7fab,0x17878b600a5b5e3,0x2fbc46f39fd3011,0x5f94c73b71a7006,0xbc3a3454a516c20,0x7de18191c8aab5e,0xf0e8d152945b081,0xf38003b744bdc82,0xb2e564ad53e86c5,0x9e12b2cbf14260b,0x1342c8a2e6f9c14,0xf5840c1b66da62f,0x631b28df5e1275d,0x91f4b4625ada0bf,0x618d5298bb76d7d,0xa17311be26ac2d1,0x8fa5a312d6d05e2,0x35a5bb317354bec,0x1243ffebdb17eb,0xa0ae4f1dd99afc5,0x8cf65f603905f37,0xeb4ac66a118beb3,0x33d97d80e414e1c,0x2e299d835b2face,0xd0e0fd82204546e,0x7faddd810bec8c,0x4a3473983168b5b,0xc95667c7029c94e,0xaccd72c705f8739,0x2cbe08dd8a506ef,0xa1ac03cb149e12b,0x44c86247afd7f4b,0xebe0840f5fafac8,0xf4566a3cb9ae214,0xff47de017d30e5c,0xa889ab22d16711c,0xe3e1cc59d850e0,0x821d0f8bf0ea21d,0x7d4f7517c8e464a,0x4e200c229e4b48b,0x2b351e5d974af16,0x75c71cbe9872e7a,0xc9e991151b8b8a6,0xf1af22f145856e8,0x456d85f2fef3771,0x117388985069919,0xff8f14e47701730,0xbf2a2f9a681bf01,0xfd36cbbf4a])]
set_option maxHeartbeats 0 in
private lemma s_11_1_2 : checkBatch 11 p_11_1_2 = true := batF_sound (by decide +kernel)
private def p_11_1_3 : List (Nat × Nat × List Nat) := [(5,84,[0x9ba204081020408,0x4c5fb2f4680ebd3,0x8bec713f76c351,0x717e5d8cec036fd,0x82fba54de940bba,0x45392f4e48ed34e,0xbef0459b89e375,0x1669bee4a7e4dde,0x2fb22541bdc1891,0x5f44171b943d46c,0xaf93dd4c6722e1c,0x7ec75c3b6f57238,0xbe3d66fdf836888,0x16920c2204087e,0xb58d7885f97633b,0x24e9f48beedb7fa,0x9867ae167b6b43e,0xafcff42fb9e6339,0x4905f85e173a80b,0x246443f6746207,0x2043f550ea9ecc,0xcb3445d1c574cd1,0x732cf339dd87faf,0xeb0108f5204185f,0x25eec84de956899,0x498198c7b84017e,0x55c163c21365aa9,0x99f2a521ca221f5,0x47e136339a5f640,0xc6e5bec6443e714,0xce48a64cbf57449,0x6ba3341d735cdad,0xb05fd110fd6892f,0x40810f9c26a3d0,0x33005b104408102,0xb4b63bc8b42279a,0x137d997d671c8,0xd71d4972a8ba4ce,0x850fdd25f4c36cd,0x79fdf748a78115c,0x10114312f438a03,0x48354a25b09cba6,0x7344ec5f59c6422,0x8102040a8a843a8,0x81020408102040,0x78762aa24110204,0x8b0254b462fb9bd,0x2489ad6445f7723,0x68ee3fab899eafa,0xfb43effd17d3021,0xb6d38cac293de9c,0x81c2b6e85f77ece,0xe92904f6bec4dcb,0x2f17c1f12f673d5,0x88cf8222fb1371d,0x9c865df5277fbf7,0xe78bd88b9883a10,0xe3710d14942552e,0x414c882cf0e2916,0x66c17059e1c5393,0x526050a4bb0e88c,0xbf38117d4630a79,0xffce429c1aaa2ba,0x6321c5e1850c05a,0x1b878a70ede3249,0xf16884bf6263c28,0xdad7e27e5aeb63e,0x810e6b6a08a47d2,0xd671c8b4c20f208,0xecc762ca9fef997,0x4bc71f384408105,0xa97c6ae0bec4dc7,0xc34a466114ef68e,0xf83f6222ceba070,0xecfa22216781a4c,0x36cd85f5c641394,0x69f6aa2e35f5d4,0xb38887ebb8108fd,0xad967607d43f4b7,0x810d78c9d41f53a,0x7b419794e8cc440,0x292b309729b08a7,0x8cbc2314f2b1730,0x1fbb33c1d002130,0x605])]
set_option maxHeartbeats 0 in
private lemma s_11_1_3 : checkBatch 11 p_11_1_3 = true := batF_sound (by decide +kernel)
private def p_11_1_4 : List (Nat × Nat × List Nat) := [(5,83,[0x808102040810208,0x80820408102040,0x404081040810104,0x389922204081020,0x40811fb0668701,0xbb956da88408102,0xfd3fe7b17ec19a1,0xfa7fcf62fd7fbdc,0xb944ba05faff7b9,0x90b58d8b4ca4c1b,0x1de94c17e96361f,0x79bcb22fbd1685f,0x5f32211e2a17316,0xbe645fb0674841f,0x1cb4bf60ce9083e,0x2047dd2cf6cbb7,0x647d65d92f16221,0xc4e45cc5ce3a35f,0xa85cc59e6f2c8b4,0xd1685f1de94c178,0x3040766d73ba2fb,0x3378f381b99259e,0xacbb25e2c4423d6,0xf1e7037324bec8f,0x11536c4dc97ac66,0x4081020408fa456,0x1a3804204081020,0x4cc443f5c850abf,0x2043f6329c76708,0x26972dd9e412110,0x6c0cbe51a90fafd,0xa20ee9d22cc05f7,0x58880cee307699e,0x8edfa7726ee17d0,0xa22fdff3dc22f14,0x300344040811fac,0xde9ebf2f13188cd,0xe88d7cde8097850,0x4110fbbaf524cab,0x1067a72073d227e,0x7ad444081020204,0x2102342277b4916,0x5f51a4d00b195fa,0xaa4332292819f32,0x339575cdd77a088,0x56cd9831606580d,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204082040410204,0x20408102040810,0x102040810204081,0x810204081020408,0xba833e002102040,0x2ecc53fc5fb2185,0x5d98a7f8bf65f05,0x1bbcda617ecbe0a,0x704a1428fd65c32,0x38bf12cb402535f,0xdd7e25968094ed7,0x5a67a00c37029ff,0x51fa5146684e9b9,0xf382aecf64e8382,0x42f04486dddc211,0xafebb6b84cfc5f6,0x8102040810217c,0x408102040810204,0x734d2e884081020,0x48240887de6c791,0x18fbd7e92dd356c,0xd4d105ed02e055c,0xb72fbb5e5afdbe0,0x445b84001f66a25,0x443ef3758bea238,0x3c533a4fee8c3b4,0xbe1102040810204,0xaa2fbc0600eef21,0x945f9f95e8bbb77,0x96be5951ffc2907,0xc17d5264361bbeb,0x62f1439cf09c27c,0xc5f332a55603e03,0x2366a9c1118ab3c,0xc50bad3792cafc4,0xc418961b5b6838b,0x81020408102047,0xe12744040810204,0x40443f631b28df5,0x8cbf60d215466cc,0xf96e11e23d15d0f,0x10fd57e6af9eb7c,0xf3350d9b0264408,0xa3737cb2cb8bf55,0xc6530d626517ec1,0x3126cd88810f150,0x142911d7e92004d,0x2040810f9bd012f,0x20408102040810,0xdd00af592340881,0xa887438f87317d8,0x9d1143e46562fc3,0x2c8f479f1805392,0xa616d0eccaebf49,0x1ce6546f02d7ebe,0x25b866055f2e6ae,0x89b147dd245faba,0xa804e178c4b45ad,0x87438f873133cdd,0x5c0b1ddb42fc3a8,0xea583320e5cc71f,0x521a616f0aa489e,0xdc3302af96cd5b7,0xa52a5b152fd5d12,0x56234b674cf375e,0xa468a0443347425,0x7ae5f0bec59a10f,0x40e81d78672c42a,0xbbb110d13edef4b,0xe5a29c938f38fb9,0x1021300a9c17a0b,0xa2ae609f708f088,0x3823b9a7031c17c,0xb61ae4363ab229c,0x4bc7710568f6463,0x46bb3ffc22043ec,0x4a54b62a5f62fdb,0x510e220419e6ebd,0x268c59e98f85e78,0x6fecb91010015df,0x7a725d7ee1d])]
set_option maxHeartbeats 0 in
private lemma s_11_1_4 : checkBatch 11 p_11_1_4 = true := batF_sound (by decide +kernel)
private def p_11_1_5 : List (Nat × Nat × List Nat) := [(5,82,[0x810204040810208,0x81010208102020,0x204081020810204,0x40808102040810,0x204081020408102,0x20408101020410,0x102040808104081,0x408204081010208,0x81020408081020,0x404102040808104,0x20408102040820,0x102040810208101,0x810204081020408,0x81020408102040,0x408102040810204,0x40810408101020,0x204081020408102,0x40810204040810,0x204081020408102,0x20404082040810,0x81020408102081,0x408102040810204,0x81020408102040,0x408101020408204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040])]
set_option maxHeartbeats 0 in
private lemma s_11_1_5 : checkBatch 11 p_11_1_5 = true := batF_sound (by decide +kernel)
private def p_11_1_6 : List (Nat × Nat × List Nat) := [(5,81,[0xd3180e69ca31731,0xfaecd8ccffe1562,0xec713ce88244085,0x40810204081023,0x3f9826c33108102,0x75095f5e42fd721,0xea12bebc85faf8f,0xb481c6d58bf5f1e,0xfe28f4d717d2587,0x580932d02fa42c9,0xc8cfa8052840df,0x72ff6bc6bf5f539,0x371298d17dd78b3,0x2934d9429c94330,0x4036a885f5c7bb4,0x7a6c5e0be4c8ee2,0xa2102047eb286e9,0x65faca203203502,0xcbf13f835b62e19,0xd7cdc547ee00de6,0x2fbba1705ba5fbe,0x5f382ae91b1acbe,0xa725b091bdbdf88,0x7eb2dfb75a71f68,0x4838a85a3104204,0xbdc50d7349cbea3,0x578d2252d69337f,0xa5157754002a8ee,0x9f521df905e98c,0x42d188210234568,0xeba7685f51a41c5,0x6f5048a4e356edd,0xbaa00149bbd60d5,0x20408f4c6528ab,0x68d70a1108aee21,0x5edb69ac715a45a,0xe8af476fe5a80bf,0x9c8679307ecf17d,0x333821f8e11089c,0xd4d8d9057c2fb23,0x20342c37a44be65,0x4ea12021023eed0,0x69de405a2d6d56e,0x90ef38a725391ec,0x7f23012f8d50965,0x204082607e2833,0x8e15f7798a61081,0x9a4ccacecd42fd7,0x1badb9ce7985f76,0x349af2bcf8099ea,0x1affacdac617d10,0x209ad43b202be38,0xa0f22a10811fac8,0x81fc7c2faafb2b1,0xb569f457cd89267,0xe53e5897c6511de,0x8ad0844942559c0,0x78c1337b895e79a,0x40892ec3b461b3,0xd933a1020408102,0xb2675fad962e696,0x81023f5b2c5cd2d,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0xf2d37248ca0d584,0xe91c417874cea0b,0xbc8fabac1dde717,0xf400425f9c65faf,0x12ac6f8d570a84c,0xa887dd5238c54bf,0xae11e7f33cf9d7e,0x78206e737573ae6,0x684bdbe28fe45f9,0x9dc78c311838a50,0xb0a080e3fd614e4,0x114b10d88408fa0,0x9b6118c17d300f8,0x6ee3302293f4aa6,0xde0bac04be33a52,0x4081022376a9db,0x204081020408102,0x20408102040810,0xa8aa5c59722d081,0x2a51340dc1e2faa,0x1ccf013c745f64,0x19ea2e46a8897cc,0x10dea71a2897eb2,0xf05fd538842fa3f,0xae4b5b38e455242,0x501ff8a070bec5f,0xa05fab05812f912,0xd3e1fa5d02cf28e,0x2102040810fd3a1,0x5f96efbb54a1350,0xbeb34de59a48854,0x49e04fff752d340,0xfbc43c19c19fc5d,0xf28cf2c326f6a62,0xc2e41fd1d2f5505,0xcd535acad478c0b,0x3bfb58443df3b16,0x275a2340d9ffe29,0xcfaf07253efbc5f,0xe7087e840810236,0xbf32417ed21a21c,0x385e42fd23ff8e0,0xa33075fa47ffd1b,0xa4640b9ad1285c8,0x40ba17d8dcfdc64,0x532a2fb17f75b29,0xc6dc52782dcacc6,0x1b06bf492c62e57,0xec0d7ebea5f558c,0x3fc2e6ae1c6c17f,0x7775f5c7c337cc1,0x14b45454f5c1fd,0xba1665229d95108,0x52fb17f75b2940,0xe59948a7654420,0x40aa3b9563f44a7,0xe16cd5b7470b28f,0x22fae3e19be609f,0x85cc71f309b200a,0xbeb3228ea47757,0x15f2757fcba1aa5,0x2fb172b928b8869,0x52824874805b500,0xa4eff78a39dd854,0x7e8f565df085a68,0xfb172b928b88691,0x7c9bdcd85d7bda2,0xf571695f2986df5,0xf9534f54919b08b,0xf3ef0e3f84bd812,0xbe264a6c107cbac,0x1570d50747eb45c,0xbaa33ba480ce0a7,0xcebde6dd28ec149,0x7c40793e5450292,0x9f54d3f7d704527,0xb615a8fb3cf0b98,0x3bd5ec2f7a813e6,0x53b49a0be9e2fae,0x3dc7b300d2c4be5,0x5b510db50b8b3b0,0x87d2a1c05015999,0x73462510e227e9b,0x26deaa9bc5f28a,0x99a788e728a70e0,0x73ed7b114118ed7,0xf2630a851231d89,0x4b2eafdb45f6290,0xc146b50c8b3cfbc,0xd460532117c87db,0x86d2889e229decf,0xf27ca8a0452d1b3,0xd1d2ba8a4ef880,0xc80034711302936,0x2968835])]
set_option maxHeartbeats 0 in
private lemma s_11_1_6 : checkBatch 11 p_11_1_6 = true := batF_sound (by decide +kernel)
private def p_11_1_7 : List (Nat × Nat × List Nat) := [(5,80,[0xfd7a449e88d5951,0x20408081020408,0x102040808104081,0x108102040820404,0xafd78e15910780b,0x5f966509a5a7269,0xa72636669ff8564,0x7eb1aac9a27b5c6,0x679f4b9c86646fd,0xfac8208e05f9ea2,0xcbb959679090811,0x93095c0f4c2fd59,0x3e056e4757cd8,0x848d5bf30899e49,0xc5b66278844c02c,0xb9cd21415f26e3f,0x5d888408afbc202,0x926d7eb1c272d72,0xcd08a94299cc1a8,0x22be6aef5044eae,0x111771dde2420bc,0xab4204081020408,0x23f5a6d1a6de81,0x5312df4be888081,0x61822dc4d17e91f,0x749cb9037a94204,0x63e04a8221fad34,0x2040811392771d,0x102040810204081,0x810204081020408,0x81020408102040,0x410204081020404,0x97ba10204081020,0x43b5f848243c795,0x4d6bf3ec61ba7a1,0x8317bcc00881530,0xae2fcfbf68c4082,0x2b539282f776583,0xa8b2c90df62d8d1,0x9414bd7f96cb0b7,0x4e49287e302f4b8,0xce2ddfb5d1fe32d,0xc73ab2421020408,0xc2efac45282c84c,0xa41cc98b3d3100e,0x5b444045c1a2af1,0x128bf49d8490f24,0x4087ce1baf54d7f,0xf3efee6d7d62b04,0xf91430d24b534eb,0x41675379bacaa12,0x72e49bf24fc9109,0x73aff42d8ce2fce,0x23137c36b5357cc,0x364087a37443f5d,0xa62e97fb899e7ab,0x453220408754d45,0x16e46512bb6cc1b,0xfecaa4527965da1,0x61d1f894d6012af,0x8105f21958a94df,0x22cdf1be4622040,0xc39349571357cc3,0x6a5c098b36b3cc9,0xc781e8a0f132983,0x4e15204aa28dce2,0xb02e45a220b6081,0x6b24eb59ea6919,0x8178844338c9ce6,0x3299582311])]
set_option maxHeartbeats 0 in
private lemma s_11_1_7 : checkBatch 11 p_11_1_7 = true := batF_sound (by decide +kernel)
private def p_11_1_8 : List (Nat × Nat × List Nat) := [(5,78,[0x61eb631d1000408,0xc2044d00fd6a0a6,0x440010d31004d65,0x34ca48c9500c628,0x544e0709e055240,0x810408100042a,0x40800204001020,0x1020408100,0x20400104040810,0x102000010204080,0x408002040010,0x20408102041,0x102040810200,0x40000204081020,0x204082040800202,0x40400102040000,0x204081020008100,0x408102000000,0x102040000204081,0x810200000020408,0x81020000102040,0x408102040000204,0x20800204080000,0x204080000008102,0x820408000040808,0x102040810202040,0x800000000000008,0x80820408102040,0x208102000000204,0x40800000081020,0x2])]
set_option maxHeartbeats 0 in
private lemma s_11_1_8 : checkBatch 11 p_11_1_8 = true := batF_sound (by decide +kernel)
private def p_11_1_9 : List (Nat × Nat × List Nat) := [(5,77,[0xd34ba784c6e4071,0xfb05f69790aef42,0xf38e47210a62201,0xeaf43edbb8405e1,0x403d1e53d4403f5,0x2d1e959a48b2cc8,0xacbafcef17eb96,0x81020008cd37e,0x40810204001020,0x200081020400000,0xf5f58cad59ef204,0x8d766e4f976c403,0xfa5cdebc45e8b4c,0x251805cec8807eb,0x204081000454a4c,0x20400000040810,0x102040000204081,0xbcd884080000408,0xcd51699ec7a5e7a,0xf100fd7b6eb2731,0x8cf6ef795de065,0x408000040810200,0xde6c78c37d82f08,0x99dfc570bf10807,0xdae3bb7154515f3,0x2d7eda904ba2fb9,0x408000040811e1e,0xab5115861080020,0x8e7f99100fd90fb,0x96cc9e2d336f61b,0x2b01885f7a3334a,0xc5dbb6bef45892f,0x7fed7168b0c6a94,0x4000009c9cbb2ad,0xbec8f5610a472a0,0x7cb93961b733130,0xbe7e22fb2c7ffc1,0xf7a2c4979580c42,0xfc45f658fff8201,0x76f7e378ca6457c,0x5cbb3c00356bee,0xdcb2a52e5be17eb,0x9024a73c3602fbc,0x9e2664800001283,0x66fa517dd23042c,0x6c702cf6b2e67b,0x8e54c59654e219c,0xefd08bef0468b7f,0x27ab17dcf32c9bb,0x880009c9092fd7c,0x17cb3249523267f,0x2b6181b3a4065df,0x5a6176cd0d63b06,0xbee79964ddf7e84,0x151b8e6378664dc,0x67ff582672e4000,0xd9d2032ef8b983,0x7bc149ff8f15b0c,0x663ff799100fd7b,0x7104443e2b3e6ec,0x37cf93c05faa02d,0x2250a038b4c743d,0x4b0840004e4a744,0xf538acf3a8c9a16,0xb2d17c425dd8b4b,0x1742fbc3bd9bf40,0xe305f7896c89fb6,0x3e700b8e6ec9,0x9ecc5153f1233e2,0x38ea26b18be6ac5,0x9e12b2cbe08dd8b,0xba7a924dcb98804,0xeaa1eeba388477c,0x422643123d7de6c,0x6972f503e2fd7d6,0x3246000001392bd,0x4b350259b8eb44,0x5165977c8ab7661,0x8fd771be459b25,0xd999ebfd33f4204,0x88e7fa3ef00beea,0x40c3803771168b3,0xe0dd06d5ea2cf0c,0xa21128501c5f78a,0x1841d2b7d8a7253,0xf383624a2159f00,0x98064,0x74c8f0411183000,0xf19b8dec2be4f7c,0xae44dbec59c7820,0x6769f280bdd320a,0x779fa7697b698a3,0xff4cfd08ab819d3,0xd5f812fbab6667a,0xb90000655efd35c,0xd2e60d9ffd6099c,0x1157033a6ef3f4e,0xe1dd91f15395b22,0xe6fb2bd10b28205,0x2201ffd3683408b,0x69a535118000007,0x7316842ce3a660c,0x45ce211990a7f21,0xc8905391dc05cc0,0xfca8a5059e2ace4,0x3f4db2efd2a,0x5e48e9a5fe1180,0x227f535648c2eca,0x1706])]
set_option maxHeartbeats 0 in
private lemma s_11_1_9 : checkBatch 11 p_11_1_9 = true := batF_sound (by decide +kernel)
private def b_11_1 : List (Nat × Nat × List Nat) := p_11_1_0 ++ (p_11_1_1 ++ (p_11_1_2 ++ (p_11_1_3 ++ (p_11_1_4 ++ (p_11_1_5 ++ (p_11_1_6 ++ (p_11_1_7 ++ (p_11_1_8 ++ p_11_1_9))))))))
private lemma t_11_1 : checkBatch 11 b_11_1 = true := cb_app s_11_1_0 (cb_app s_11_1_1 (cb_app s_11_1_2 (cb_app s_11_1_3 (cb_app s_11_1_4 (cb_app s_11_1_5 (cb_app s_11_1_6 (cb_app s_11_1_7 (cb_app s_11_1_8 s_11_1_9))))))))
private def p_11_2_0 : List (Nat × Nat × List Nat) := [(5,76,[0xfd4e61e48252c01,0x7c9ee81e61d4ba2,0xf5f57e559caf9c5,0x8d68169257e8403,0x8100040800234c,0x400000040810204,0x40000204081020,0x404080000408102,0x408102041000,0xaa2410800204080,0x54100fb9bd78762,0x22cf6b62bc34af,0x85fa9d0ad6e985,0x22f937bfe49f35,0x100040810000081,0xfae35a2048d72c2,0xc3c59c4fbd081c5,0x6a1c1cf91080023,0xb5ac2b110fbc91b,0xe6b1e42fbb41096,0xc80000128390214,0x87dd230392f3159,0x7b351fee380f508,0x622040000204086,0x85a2b4228284e10,0xcbee798ce413544,0x2f9199501ec0e2,0xf96746560596400,0xeeb6315200b0bdb,0x20400002040857d,0xd66a63abc440010,0x5c10a72c0beefd9,0xbae3691cd7ebac6,0x30fae80005ece7a,0x475517310742018,0x34182bcdeaedee7,0x86201392334d9b4,0xe457a8c7dfcd559,0x403c39f4ed01b6b,0xb38e90be52032d8,0x7ea55fa2e84c6a8,0x98e1ed11010204,0x74cd3262fbb34b5,0x1e96233551e2717,0x2c14443ef14598,0xbc260a506b37903,0x4af3408f32,0x71f088180000000,0x97297c98579955b,0x4ec2cc871f12dc7,0x2221f236002bcb2,0x117069c9ecead13,0x20400000040810,0xac66d99ab548841,0x2428e595bb51151,0x19784629e562941,0x4c3846000000261,0x8948a9477dbc72e,0xd1d16bb9becc334,0x710097f2b5d2df9,0xeca6c0f264c8f])]
set_option maxHeartbeats 0 in
private lemma s_11_2_0 : checkBatch 11 p_11_2_0 = true := batF_sound (by decide +kernel)
private def p_11_2_1 : List (Nat × Nat × List Nat) := [(5,75,[0x408102000810004,0x40810200000020,0x200081000408002,0x408102040010,0x2040810204000,0x810204001020400,0x1020400002040,0x400000040810204,0x40810200081020,0x204080020408000,0x20408102000010,0x102040000004081,0x810204000020408,0x80020408000040,0x8102000010204,0x711000404001020,0xfd7fced4177c8,0xd325c94454e69a1,0xf7a33121ac979a2,0xa3340f570838221,0x9147948ab76c5f7,0xaa6e05900000250,0xb697d10fba5b75b,0x453a2cd50b92cc3,0x60201faffd00077,0x11a64bc4e0f219,0x102040000004081,0xd30f43641fc2c84,0xd198998b36bb17d,0x390d51e5aa142fb,0xeda5f4600000139,0xeaf66b3542e4b30,0x1000466a855d7a6,0x810000001020408,0x81000008102040,0x408000000810204,0x40800004081020,0x204081020408102,0x810,0x102040810204080,0x810000081020400,0x80000008102040,0x408102040810204,0x4081020,0x204081020400000,0x20400002040810,0x102040810204001,0x81020408,0x81020408000000,0x2040810204,0x810204081020,0x204001020408000,0x20408100000810,0x102000810200001,0x810200000020408,0x100040])]
set_option maxHeartbeats 0 in
private lemma s_11_2_1 : checkBatch 11 p_11_2_1 = true := batF_sound (by decide +kernel)
private def p_11_2_2 : List (Nat × Nat × List Nat) := [(5,74,[0x400002040820008,0x780210004081020,0x8221f78e6b84132,0x45f791f27fa69d6,0x33d9b3de7faa6e,0xc030002bff90000,0x9568fde4110fbc0,0x20408cd4b5a,0x408000040810204,0x10204080020,0x404001020008102,0x410200001020,0x204001010200081,0x8102040800,0x40810204080,0x4081020408,0x20408102040,0x408102040810204,0x4081020,0x204081020400000,0x820400002040810,0x101040800004080,0x410204000000408,0x810200001020,0x204081020408102,0x40810,0x102040810204000,0x810000001020408,0x408102040,0x102040810204,0x40800204081000,0x200081020000102,0x20000002040810,0x2000810004081])]
set_option maxHeartbeats 0 in
private lemma s_11_2_2 : checkBatch 11 p_11_2_2 = true := batF_sound (by decide +kernel)
private def p_11_2_3 : List (Nat × Nat × List Nat) := [(5,73,[0xfd7aafeda555e71,0x3fd54e802368900,0xa140000a1428a9,0xf8c82a210004081,0xd8f0905f7865fcb,0x1bd6e0beefffb0a,0xec40004a0b672c8,0xc0be4c3856f47d0,0x145ea544880fc51,0xdac621020008500,0xec201fafaae2426,0xa85a646a304a1ae,0x3ebeed04db945ac,0xe17eb05c0c9a486,0xa2fbb6dfea36429,0x128379ecf6e545,0xdebc64d23d48000,0xa48f4be8e417dca,0x70afd0b3da2cf66,0xf3768484b459a92,0x84b477f0403f5ea,0x4bfe2dbeacf8033,0x1f90cf517dcd006,0x81092aa2fbb4176,0xb05100017ce460b,0xca2f9323dcf142,0x2d757a9693864ed,0x7c8bf5a714432d8,0x51d7de4dfda0490,0x5a2fbcfd82802db,0x128379ecf6e54,0xc228be6f21f6800,0x10b967b1fa897dd,0x19c25a3bf82a95,0xc7a4f21a428567c,0x6283431de8bf5d,0x53d7146093d7dda,0x58c761d6b72d151,0x564d2b9248464b1,0x9eb83faeeebef04,0xd1e4c0274968a8a,0xec3f219ea26744d,0xca42d2e305f7682,0xc7e894e1ca72537,0xdb915130154772a,0x297c98,0xfdd6c90e86c4000,0x2ca12f5e21cbec5,0xb11fa3dc3097b7f,0x93864ed0ca2a90c,0xe4b0bdab5257a96,0x3676425938bd4a7,0x3c8bb561116da5e,0x8a0d0c77a2b8363,0x64d2b92485f7681,0xdb0c87d08bef045,0xe963840006783ef,0xab088be58795176,0x11b995c1b19e45d,0xe1e02fd4ccb2a1f,0xd6c45fac823fbbd,0x20002506b355814,0x57c713ee34f645e,0xae0d38771e197c8,0x7dd53361af8eac0,0xfd7569312ede971,0x277fba188584c62,0x4501cd254f10001,0xd053db99522f0b8,0x281e9439ac56640,0xf9c6aabc402f9b1,0x18059728bd2b1f0,0x69250a147dd9319,0x7c5fa94bf09ac6d,0x68bef1291f6efae,0x2d49ddc4043284a,0x28fb99e4a068968,0x941b249735d1601,0x177ac493c56eae2,0x4c0000000000001,0xaf937b9b0ccc070,0x78514b8cc76d7e0,0xb321184b09d407d,0xe1708c49adda622,0x757796205d5a251,0xa1428519c,0xa5d5e453d12850a,0xc2a47c43e2be6b6,0xb5c6f3d2857c304,0x865852f0a50490,0x50620000057d498,0xd705f2421e8ebde,0x960a94939672aa9,0x847b60f407158b,0xd7ea7a82429f498,0xe656016183ea1d,0x4b73bf81cc68800,0x174472199891679,0x31fb0c355108ab8,0x664eb45b02679a2,0x949bb0aac528326,0xd88c0000024a0d1,0xe15ea4dc820fd97,0x8ab7c98d3fc523,0x408100000010204,0x10204080020,0x1020408102,0x408002040810,0x200081])]
set_option maxHeartbeats 0 in
private lemma s_11_2_3 : checkBatch 11 p_11_2_3 = true := batF_sound (by decide +kernel)
private def p_11_2_4 : List (Nat × Nat × List Nat) := [(5,72,[0xf0ebf8930314d31,0xcdc0561359da100,0xb7007632da108cd,0xc692cbe4d10fbcd,0xd535fc4a2fbb5e0,0xe9c800001f386eb,0x88697b4c53a5aa,0x85f398b6e0393e2,0x5b2220400002040,0x8235f7896379cfa,0xc18bef0c02b4b70,0x787466efc8de,0x3d9a3e6dd065ac4,0x71d43cb00479b0b,0x13e90e7ade04516,0x7218ddbe0e3100f,0x2bad9a328c2ca6,0x4d378fa8221f78,0x32c2eac5fac98,0xae0c99744270f3f,0xedde360beea3f11,0x9b7d5017358da92,0x8712110fbc05cc7,0x5fee2f143997d04,0x1d5351698ba,0x5b7249e80000000,0x356a088692a340b,0xd50a9669b92dc03,0x76f62cdcc605ca3,0x962219ecbf1b78c,0x219c74c906f0e4,0x102040000004081,0x9c3b98bb59c8c91,0xf2ce58bdb22cfa2,0xc4fa43d8ecaf085,0xa59a33abc0e620b,0x441a7e422000007,0x71a4b18059e7d30,0x2793a118b299c86,0xcb7c7b166e6fb3,0xb137c100f142c79,0x40810cc851bdea,0x4081020000002,0xdc9335a6341b110,0x50a8707c26a2b3,0xdb86f256a73c5eb,0x2444e861fb50be6,0xa627c42000007a6,0x26a5f459eb9b859,0x1ab0e0b29aa0c35,0x92f4d177cba4e30,0x53a1008dd9f8469,0x30c2b833fdd65bc,0x62011bb3df6284b,0x117067ea8209dee,0x810200000020408,0x20008100040])]
set_option maxHeartbeats 0 in
private lemma s_11_2_4 : checkBatch 11 p_11_2_4 = true := batF_sound (by decide +kernel)
private def p_11_2_5 : List (Nat × Nat × List Nat) := [(5,71,[0xd332670de8c4a2d,0x44c49be0b440010,0x8addd88403f5b4d,0x8100042f9f836a,0x688100000810204,0x7eaa00b4d0b3b9,0x6a2732b86c876e8,0xd5d069c3fef67d6,0x2d6c4bcb961ee2f,0xe6ed4028279665a,0xbdfba5767200019,0x1e310159c567469,0x4e1ff7b3eb38f04,0x8bf9cfe297eae83,0x6d1b8d110e65303,0xdcbb702fd4e877b,0x1000167be9783,0xd2be7559af4b18,0x219b98c40d70aa,0x200d9e86da0880,0xa01e093f40807cb,0x114b41592d6da50,0x5ff09f7900fd767,0x40810cb2f52a,0xe7df5b82ce44080,0x66dbb51f80bf52e,0xf52999ccb97ea80,0xb1512c8000679ba,0xfdb94159d1a420e,0x440010ce3c0f119,0x3c3be9c16bc64ac,0xd9315bbda273844,0x1773908bc3430b3,0xe7ed59c20000072,0xcadfc2219e98f85,0x1c37259c6ddbd26,0xc02400cab058306,0x2c8ea155577f]),(5,70,[0x393044080020408,0x8b7ebf53d4246cc,0x40002f651242224,0xb982ce494c3e42f,0x65d7925a3041e0e,0x4106c870a220008,0xf98f1b020127755,0x40800217051133,0x4081000008102,0x102040810,0x100040800204081])]
set_option maxHeartbeats 0 in
private lemma s_11_2_5 : checkBatch 11 p_11_2_5 = true := batF_sound (by decide +kernel)
private def p_11_2_6 : List (Nat × Nat × List Nat) := [(5,69,[0xfd4f4e80e92a85d,0xccac02c320a9a7a,0x3d7460cebc80585,0x7532a2c50c6c403,0xd4266a5109f8af3,0x232702b4908049d,0xd7de208c815c143,0x33c083f662db40a,0x26878f3275fac9f,0x70f2b7e96bf5d71,0xe88c3400033a1e3,0x62ff4ace88711c0,0x7fd2164ff956b8c,0x54d22cf057e0d56,0xd60c59eba2eda64,0x5cb0acf5720918e,0x598ef357cba,0xdf9c86c70a11e20,0xb07a4b6f324985e,0x83d5736b81358bd,0xbaa80ef82f41151,0x2e8fb6284010093,0xb0c8c590e82effb,0x974573d62004c0b,0xfcfc99305dff2ec,0x6c5d8c400a5a4d3,0x3bfeb6644]),(5,68,[0xe4fe45a3ee9b19d,0xf2c04a8d780f8c2,0x67654825cbf2221,0x878bc0e2fc70538,0x6e826a1000000c7,0xa168110be380279,0x40010bd4973537d,0xc7866f894f7e684,0xf4f3c0aebc6c400,0x2f4]),(5,67,[0xfbb2ba642eaa351,0x7ce1a7de64fd082,0x1a641e368880021,0x61d8330807cafc1,0xbf60088544420f7,0xf08065351e4fbe,0x37b60c96369c4])]
set_option maxHeartbeats 0 in
private lemma s_11_2_6 : checkBatch 11 p_11_2_6 = true := batF_sound (by decide +kernel)
private def b_11_2 : List (Nat × Nat × List Nat) := p_11_2_0 ++ (p_11_2_1 ++ (p_11_2_2 ++ (p_11_2_3 ++ (p_11_2_4 ++ (p_11_2_5 ++ p_11_2_6)))))
private lemma t_11_2 : checkBatch 11 b_11_2 = true := cb_app s_11_2_0 (cb_app s_11_2_1 (cb_app s_11_2_2 (cb_app s_11_2_3 (cb_app s_11_2_4 (cb_app s_11_2_5 s_11_2_6)))))
private def k_11 : List (Nat × Nat) := [(4,120),(4,116),(4,114),(4,113),(4,112),(4,108),(4,106),(4,105),(4,104),(4,102),(4,101),(4,100),(4,99),(4,98),(4,97),(4,92),(4,90),(4,89),(4,88),(4,86),(4,85),(4,84),(4,83),(4,82),(4,81),(4,78),(4,77),(4,76),(4,75),(4,74),(4,73),(5,120),(5,116),(5,114),(5,113),(5,112),(5,108),(5,106),(5,105),(5,104),(5,102),(5,101),(5,100),(5,99),(5,98),(5,97),(5,96),(5,92),(5,90),(5,89),(5,88),(5,86),(5,85),(5,84),(5,83),(5,82),(5,81),(5,80),(5,78),(5,77),(5,76),(5,75),(5,74),(5,73),(5,72),(5,71),(5,70),(5,69),(5,68),(5,67)]
set_option maxHeartbeats 0 in
private lemma te_11 : checkCidEmpty 11 k_11 = true := by decide +kernel
private lemma cov_11 : CidCovered 11 := by
  refine cidCovered_of_forall 11 k_11 (fun p hp => ?_) te_11
  have hkeq : k_11 = (b_11_0.map fun t => (t.1, t.2.1)) ++ (b_11_1.map fun t => (t.1, t.2.1)) ++ (b_11_2.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  simp only [List.mem_append] at hp
  rcases hp with ((h0 | h1) | h2)
  · exact mem_batch_exists t_11_0 h0
  · exact mem_batch_exists t_11_1 h1
  · exact mem_batch_exists t_11_2 h2

private def p_19_0_0 : List (Nat × Nat × List Nat) := [(4,240,[0x0]),(4,232,[0x82568acff5ba92d,0x50]),(4,228,[0x4]),(4,226,[0x8]),(4,225,[0x9377f1f4d33d7fd,0x35]),(4,216,[0x4]),(4,212,[0x0]),(4,210,[0x0]),(4,209,[0x0]),(4,204,[0x10204]),(4,202,[0x10204]),(4,201,[0x10204])]
set_option maxHeartbeats 0 in
private lemma s_19_0_0 : checkBatch 19 p_19_0_0 = true := batF_sound (by decide +kernel)
private def p_19_0_1 : List (Nat × Nat × List Nat) := [(4,198,[0x2040800004]),(4,197,[0x2040800004]),(4,195,[0x2040800004]),(4,184,[0x8]),(4,180,[0x0]),(4,178,[0x0]),(4,177,[0x0]),(4,172,[0x20408]),(4,170,[0x20408]),(4,169,[0x20408]),(4,166,[0x4081000008]),(4,165,[0x4081000008])]
set_option maxHeartbeats 0 in
private lemma s_19_0_1 : checkBatch 19 p_19_0_1 = true := batF_sound (by decide +kernel)
private def p_19_0_2 : List (Nat × Nat × List Nat) := [(4,163,[0x4081000008]),(4,156,[0x2040010004]),(4,154,[0xbb5b3ded47309cd,0x8100040039]),(4,153,[0x2ae02c6a0b687e9,0x8100020028]),(4,150,[0x0,0x0]),(4,149,[0x0,0x0]),(4,147,[0x0,0x0]),(4,142,[0xdaae28e0d96d16d,0x307fe94d2e93d1d,0x9f090abce845398,0x40850227b9014b,0xbbfe6e97cd0810a,0x102040853b69e1]),(4,141,[0x408102040810204,0x810204081020]),(4,139,[0x5b2ff9a72d94d45,0xeb2288d6c36152a,0xa73338088b92a35,0x3334f75ad2c6dda,0x186120c092d5144,0x2fdf886cc9baca0,0xb86a695424627c6,0xd3965754e60c39,0x81020dedd1f328]),(4,135,[0x9e46c2350530265,0x41f3c9080000050,0x63d928277ccf895,0xf91df006f197710,0x92d90a9b59b815,0x36b9eb93284d084,0x10200081001e70,0x2040,0xdc3534aa1200000,0x9ddc9020a73061c,0x3c8ef46c6858fc3,0x8ef46c6858ff2eb,0xa36071a38fb7aec,0xdc6cb6f3343aa97,0xfa0dd2bce0a88c7,0xb90e84912a7ca40,0x80eca6c879d694e,0x2a44049dc87064,0x779f4fa34d3e4])]
set_option maxHeartbeats 0 in
private lemma s_19_0_2 : checkBatch 19 p_19_0_2 = true := batF_sound (by decide +kernel)
private def b_19_0 : List (Nat × Nat × List Nat) := p_19_0_0 ++ (p_19_0_1 ++ p_19_0_2)
private lemma t_19_0 : checkBatch 19 b_19_0 = true := cb_app s_19_0_0 (cb_app s_19_0_1 s_19_0_2)
private def k_19 : List (Nat × Nat) := [(4,240),(4,232),(4,228),(4,226),(4,225),(4,216),(4,212),(4,210),(4,209),(4,204),(4,202),(4,201),(4,198),(4,197),(4,195),(4,184),(4,180),(4,178),(4,177),(4,172),(4,170),(4,169),(4,166),(4,165),(4,163),(4,156),(4,154),(4,153),(4,150),(4,149),(4,147),(4,142),(4,141),(4,139),(4,135)]
set_option maxHeartbeats 0 in
private lemma te_19 : checkCidEmpty 19 k_19 = true := by decide +kernel
private lemma cov_19 : CidCovered 19 := by
  refine cidCovered_of_forall 19 k_19 (fun p hp => ?_) te_19
  have hkeq : k_19 = (b_19_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_19_0 hp

private def p_31_0_0 : List (Nat × Nat × List Nat) := [(3,225,[0x2e26951d8c8430f,0x102040000004081,0x0]),(3,209,[0xa103265743fc608,0x957881800000b89,0x173500246eca]),(3,201,[0x1020400000040c]),(3,197,[0x2ea6040c99d512f,0x1830600000]),(3,195,[0x9cc842cf1000000,0x763120a7ee62951,0xba9845]),(4,240,[0xacc0c761b44608,0x856f1ea8819080b,0xee00d3e3,0x8fa1100000c0000,0x3004e3772d624ff,0x90255654e708810,0xfc9e2b0aa3207c7,0x5494ace53b4539e,0x1d7caf64]),(4,232,[0x2040810204,0x40800004000000,0x4081020408100]),(4,228,[0x2040810204,0x40800004000000,0x4081020408100]),(4,226,[0x2040810204,0x40800004000000,0x4081020408100]),(4,225,[0x1eb417682444608,0xab6623288190804,0x20408127988c185,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x10204,0x0,0x0,0x0,0x100000000000000,0x800004000020000,0x20408100000,0x102040000000,0x810004080000,0x81020408102,0x8102040800,0x102040810204081,0x800204081020400,0x81020408102040,0x408102040810204,0x810204081020])]
set_option maxHeartbeats 0 in
private lemma s_31_0_0 : checkBatch 31 p_31_0_0 = true := batF_sound (by decide +kernel)
private def p_31_0_1 : List (Nat × Nat × List Nat) := [(4,224,[0x8e70b852579440c,0x4081020408e0d2,0x204081020408102,0x10,0x0,0x810200001000008,0x80020400000000,0x408100000810204,0x40810200081020,0x1020408102]),(4,216,[0x81020408,0x1020000100000,0x102040810204]),(4,212,[0xc183060c,0x1830000180000,0x183060c18306]),(4,210,[0x1856ee9e1023a88,0x31e348b90c22210,0x5c1c4d85359941c,0x1dc01f,0x63fbbe184000100,0x4fb127433283847,0xf3944009c6eecc5,0x2c305b0854766c3,0x111a6516b9232af,0x4419b928076a2ff,0xd7ed50be6d7994,0xea8ffbe249d4cae,0x15])]
set_option maxHeartbeats 0 in
private lemma s_31_0_1 : checkBatch 31 p_31_0_1 = true := batF_sound (by decide +kernel)
private def p_31_0_2 : List (Nat × Nat × List Nat) := [(4,209,[0x51020408102040c,0x420071cc6b44107,0x595103060c18306,0xcacf3c9317c1d15,0x2279e498be0e8aa,0xcadefc9aaf9a72a,0x325aaea443e5219,0xd1ad4a88102060d,0xd183279853361a,0x6cea58b88f3fe15,0x5032431800ddadc,0x34cda65958e09f8,0xd2a70d319440818,0xa6ac53119351fa6,0xbcbf2abf41d9005,0xec10d95d4,0x0,0x0,0x0,0x0,0x100000c00006000,0x810204000020000,0x81000000000000,0x3b8400000004,0x80413cce79e9c,0x8273d383439c1f7,0x3060c183060c00,0x3060c18300000,0xffb278662414400,0x4024cd9833b3833,0x3045414fa19e5a2,0x7d97a6ef08d3296,0x68f7110227065ba,0x144cbae6e72b4,0xdfada7891b11a51,0x85fcd1c079416cd,0x44f0d04554ac5fa,0x8febfc7fbd1138d,0x4408103001d9feb,0x278796765e339d,0x29afe9e5be68c19,0xd1a144f2d1664e9,0x8d0a27968ae0403,0xb85a237b170201e,0x247fd38a8cf6e9c,0x4081832051c82d,0x13c18e457531102,0x79fcedff5f2ce35,0xaef1685183170e1,0xd2c7eab7f4f4630,0x24f195bfd2f8bb0,0x8901a3a53a])]
set_option maxHeartbeats 0 in
private lemma s_31_0_2 : checkBatch 31 p_31_0_2 = true := batF_sound (by decide +kernel)
private def p_31_0_3 : List (Nat × Nat × List Nat) := [(4,208,[0xf8a2060c1820408,0x919cb1b153ae4c1,0x60d2fa383fd719b,0xa594363aad51020,0x2d37a044464da97,0x5c20d062d19e43d,0x98fae473,0x0,0x100000c000000,0x80000000810200,0x26f976a7f489ef8,0xc183060c008,0xfaf40cee537c510,0x58ada62e6e50cdd,0x7f808262f5447d2,0xe5ff3a26511361d,0x4811820037fa5bf,0xd8b4b2fbbbf9f9c,0x31a5046a4a9afb9,0xb705e01bc708810,0x27f5488aa3067f4,0x4e074fe]),(4,204,[0x181060c,0xc0030200003000,0x3060c18102]),(4,202,[0x1010408,0x80020200002000,0x2040810102]),(4,201,[0x1ec1d4ba960ca59,0x41020208181064,0x208102040808204,0x40810204080810,0x408081,0x0,0x0,0x0,0x0,0x100000800004,0x810204000020,0x4081000000000,0x20200101000000,0x2040808102080,0x204040820000,0x81020404081040,0x8102020410004,0x20408104081020,0x204081020404081,0x20408102040810]),(4,200,[0x81020404103020c,0x8101020,0x0,0x800004000000,0x100000000408100,0x408081040010,0x100040810102080,0x810204081010204,0x0])]
set_option maxHeartbeats 0 in
private lemma s_31_0_3 : checkBatch 31 p_31_0_3 = true := batF_sound (by decide +kernel)
private def p_31_0_4 : List (Nat × Nat × List Nat) := [(4,198,[0xca0e14ae48563f1,0x1782a53d79ad424,0x80000000000e0e,0x271bba5849ca415,0xa9a8737e0884000,0x4d6ded8a0265071,0x7154204804dbef6,0x563009b86d424e0,0xb11a6525cb16c7b,0xc8d3292e7a786a8,0x22ed3a6941bce52]),(4,197,[0xf3c4b5f53d4b1d1,0x466de2e81545424,0x60c1830604193cc,0x60c18306040810,0x30604083,0x0,0x0,0x0,0x0,0xc000060000300,0x60c18300001800,0x3060c0000000000,0x81000c080000000,0x183060408106001,0x18302041800000,0xc1830204083000,0x60c181020c00306,0x204083060c1800,0x3060c1830204081,0x83060c183060c18,0x1]),(4,196,[0xe7b1a67684121d1,0x100f67a53c0c424,0x60c081060c18d39,0x0,0x300000000000000,0x3060c000060000,0x83000c08000000,0xc08106000030604,0xc081020c003060,0x60c18306])]
set_option maxHeartbeats 0 in
private lemma s_31_0_4 : checkBatch 31 p_31_0_4 = true := batF_sound (by decide +kernel)
private def p_31_0_5 : List (Nat × Nat × List Nat) := [(4,195,[0x40888111302aa88,0x62e23cff8543675,0x6d4a6b39caa33a9,0xbfc148102041a69,0x778bf7d78ca648a,0xa22264c87182ce7,0x9a43ee822cecb16,0xfeb3fe08107ab45,0x33adbad0aaa1023,0xccaec9dd959a4ec,0x27098f,0x0,0x0,0x0,0x800000000000000,0x70000100000,0x6632ac42880000e,0x99b306766b1f262,0x393cb44804,0x16419a822000000,0x1d472259bb1c933,0x3feb3fb23,0x3f0c7540fec5420,0xd3e1826084013cd,0x204100264f41d0,0x104000000408101,0xfd52c5000040808,0x81024df1e50624,0xea1471d64199c41,0x94828d9f79a960c,0x8bfa35ed7a90167,0xedcf610398ac335,0x7f4f2df340209c6,0x59ca8409327494d,0xd1f66efd90b9890,0xfda767fae3faef2,0x408b17d1b883a,0xcf3cf847057d144,0xa4a6bfa796f9b02,0xe9f95cd19f01993,0x810204081020cf6,0xc4170682b628f50,0x2b7117582a20440,0x9cd6edf619bbf64,0xe6b76fb0b4a5e3d,0x57e55b55a52f1ec,0x6b5a9ea9c262d7c,0x80719b52f89b0,0x622042e2b0f8b57,0x55c2ac0dbbc95e8,0xac54d0810424777,0xc81fce3d60dcf32,0x1])]
set_option maxHeartbeats 0 in
private lemma s_31_0_5 : checkBatch 31 p_31_0_5 = true := batF_sound (by decide +kernel)
private def p_31_0_6 : List (Nat × Nat × List Nat) := [(4,194,[0x39ae7cc0c651288,0x730312cca335673,0xc22ca6d88408e0a,0xd7bcf4d56e4c049,0x9c263761,0x0,0x7000010000000,0xba22922ae9c4400,0x8aa0b283ac33981,0x88400000006956a,0x26f8d02b77f1d59,0x540001020204100,0x93487d092c8f224,0xd8117c23099a840,0x7382791fc6966ef,0x6fbff9de96adfe9,0x1e863cda8076f1a,0x44040811c1a14bd,0xe0232b9e1c794b1,0xe1225b0f4c6ab0a,0x34297a3d0c79b54,0x328b8a668504438,0xe39c])]
set_option maxHeartbeats 0 in
private lemma s_31_0_6 : checkBatch 31 p_31_0_6 = true := batF_sound (by decide +kernel)
private def p_31_0_7 : List (Nat × Nat × List Nat) := [(4,193,[0x8f712205102040c,0x1f6a3064e0ab381,0xdf19d5a536aaa1e,0x608cf07f4962d3b,0x47d89d439aef8b,0x833d77f79d9873b,0x489020408102040,0x978fad8ca68460c,0x963a8d0dcdafced,0xfc22391bc56f6c7,0x41602304270932,0xf188180f5631e68,0x81023aea9795b2c,0xe9a93327446240,0x33aa2,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100000c0000000,0x408102000,0x2040800000,0x60c18300003800,0x3060c0000000000,0x70e4c100000000,0xfbc440000000000,0x39375f94fd9268,0x71102040c000000,0x64df860d16de3d4,0x97661ecf9140a30,0x5e66d96e67899e6,0x79788d1fd32ae07,0x71010c,0x0,0x9ff9675dca3040,0xc5632407d18102f,0xcf2a9,0x1c70d0ccebf5080,0x830204083004d47,0x181020c000000c1,0x81010204100000c,0x80810400000040,0x204102040800004,0x40810102040810,0x408102,0x20404081040000,0xf05921b42000001,0x9ea102049dad477,0x5d9a8e38e2f7647,0x2cf258e4e00c1cf,0xedec0b4928b820,0xb56b0ac83080408,0xef9d550812649d0,0xbe102cddef159b9,0xc008171e2be38f6,0x40810204183060,0x60c183060c18102,0x600000060c1830,0x60c1830604081,0xf29981aceaa0510,0x95b6b5591de2cde,0xc75c39013c4673b,0x4081020408d397,0x7b98fe38b2c4142,0xfd12b9740881137,0xf70f6bd0664f022,0x60407b42d382183,0xe4d2745890d4d29,0xbcd9989d819ffbe,0x442a466c34a4804,0x88810ee05334756,0x1f9db2f1608ed7c,0x214c98dfce9d00a,0xbda288081023ff9,0xe4f66f2dbac520b,0x9da74e0ab0e879a,0x887dd5c94791d17,0xfeee58e4f080c06,0xdbb898144d51820,0xddc4c0a26a9d78a,0x2311899184ebc56,0x810204083e4723,0x810206040810204,0xf30cd35362196a8,0xa624960d151831b,0xc07dabf58b7e619,0x3ed5fac51cfbdb,0x4d8865aa8e7dede,0x102060c6fcc334d,0xdf2a36e81e61088,0x1f8ffc401ce8466,0x3ff0ff7fe118e33,0x38cc7e])]
set_option maxHeartbeats 0 in
private lemma s_31_0_7 : checkBatch 31 p_31_0_7 = true := batF_sound (by decide +kernel)
private def p_31_0_8 : List (Nat × Nat × List Nat) := [(4,192,[0x0,0x0,0x0,0x0,0x81020000000,0x183060000,0xa30f1ece1762880,0xc1000000007277c,0x3328a06417db5a8,0x1dc9ac06b93160,0x60000000000076,0x10208000060c081,0x10204100000810,0x1f1d28000004081,0x9081277c874e3d1,0xcd0c73b3a506282,0x692fa01f0422306,0x60c081020c0080,0xba3c18dc400c183,0x22020409031a270,0x5c6acaa71afc1b2,0xdc52f6a746514e1,0x98b99bb2a95e08a,0xfda8e7770342206,0x1ee744196054773,0x14608081021d7ff,0x8b7a093b8a44504,0x27d89881c462881,0xd2a]),(4,184,[0x0]),(4,180,[0x0]),(4,178,[0x0]),(4,177,[0x0,0x0,0x0,0x0]),(4,176,[0x0,0x0]),(4,172,[0x0]),(4,170,[0x0]),(4,169,[0x0,0x0,0x0,0x0]),(4,168,[0x0,0x0]),(4,166,[0x0]),(4,165,[0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_31_0_8 : checkBatch 31 p_31_0_8 = true := batF_sound (by decide +kernel)
private def p_31_0_9 : List (Nat × Nat × List Nat) := [(4,164,[0x0,0x0]),(4,163,[0x0,0x0,0x0,0x0]),(4,162,[0x0,0x0]),(4,161,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,160,[0x0,0x0,0x0,0x0]),(4,156,[0x3060c]),(4,154,[0x20408]),(4,153,[0x810204081020408,0x81020408102040,0x204]),(4,152,[0x10204081020408]),(4,150,[0x7241c]),(4,149,[0xc183060c183060c,0xc183060c183060,0x306]),(4,148,[0x183060c183060c])]
set_option maxHeartbeats 0 in
private lemma s_31_0_9 : checkBatch 31 p_31_0_9 = true := batF_sound (by decide +kernel)
private def p_31_0_10 : List (Nat × Nat × List Nat) := [(4,147,[0xca0204081020e1c,0xccd68ce253940e1,0x11ce22044098b05,0xe4c9bb1c84aee8,0x7]),(4,146,[0x7bec426eca2041c,0x35bf8441c9bbf5e,0x38b853ad6a48]),(4,145,[0x8102060c183061c,0x81020408102040,0x3bfa3408810204,0xaf35392264eb77d,0x3244e666cba95af,0x83060c183060c18,0xdee63f4cf3c7b51,0x818d801efa2044d,0xf5421e9b59ca671,0xa4ae480cb7d801d,0xdaed1072592a11d,0x94ebf944cf80eff,0x30665d0f2d3ba8,0xb081f09af544081,0xded48a8c18df2bf,0x3f43d5be57f6103,0xfa1ea9bd52a8243,0x4dea9541219]),(4,144,[0xe0a20408102060c,0x259cccd780f284b,0x62deb29a5421b73,0x4717fd06a881830,0x45498b85668a10f,0x98728c10b76090d,0x13bee5bc977a]),(4,142,[0xf4e06a72d37e995,0x1afec63c81dcd2b,0x1c]),(4,141,[0x4183060c183020c,0x183020]),(4,140,[0xc083060c]),(4,139,[0x410204081020208,0x102020]),(4,138,[0x80820408]),(4,137,[0xd471bff49bc0645,0x7138c8fb74e1424,0x67d33faa6d6ae0d,0x865969202259a79,0x30204183062deb2,0x810408102020818,0x102040808204080,0x204080810208]),(4,136,[0xddf544b6ce86b05,0xef16e414b3c64ec,0x208101040c0830f,0x20])]
set_option maxHeartbeats 0 in
private lemma s_31_0_10 : checkBatch 31 p_31_0_10 = true := batF_sound (by decide +kernel)
private def p_31_0_11 : List (Nat × Nat × List Nat) := [(4,135,[0xcd8cdef6f9e411,0xefd90b0af33e82c,0xad3e84ad8ca5066,0xf32c4f6008408d2,0x564319e05f9e329,0xe39e0bc]),(4,134,[0xe4710101f7c2ff5,0xc328cb275890422,0xe39]),(4,133,[0xd21990428f879f5,0x2a00d459d5703ec,0xd0c9458a29b1d67,0xe2b8344728408df,0xfb4a4a2f5ff289a,0x83060418fc7ccd0,0x1830604081060c1]),(4,132,[0xf9440449d32fd3d,0x4d62cc7464ef423,0x604183dc]),(4,131,[0xaf54ec61ab3b088,0x8b27a530b735467,0x9541219fa1eb1ec,0x5d9148102044dea,0xcfaaba7212e49bf,0x17b6d911dbdd4]),(4,130,[0x4372a184a5a6351,0x6adf0ebff7a4422,0xbb3]),(4,129,[0x4622d5ba9754608,0xee5dcc691ab1f1d,0xa8c48102044dea5,0x17b6cb7b0aa708e])]
set_option maxHeartbeats 0 in
private lemma s_31_0_11 : checkBatch 31 p_31_0_11 = true := batF_sound (by decide +kernel)
private def b_31_0 : List (Nat × Nat × List Nat) := p_31_0_0 ++ (p_31_0_1 ++ (p_31_0_2 ++ (p_31_0_3 ++ (p_31_0_4 ++ (p_31_0_5 ++ (p_31_0_6 ++ (p_31_0_7 ++ (p_31_0_8 ++ (p_31_0_9 ++ (p_31_0_10 ++ p_31_0_11))))))))))
private lemma t_31_0 : checkBatch 31 b_31_0 = true := cb_app s_31_0_0 (cb_app s_31_0_1 (cb_app s_31_0_2 (cb_app s_31_0_3 (cb_app s_31_0_4 (cb_app s_31_0_5 (cb_app s_31_0_6 (cb_app s_31_0_7 (cb_app s_31_0_8 (cb_app s_31_0_9 (cb_app s_31_0_10 s_31_0_11))))))))))
private def k_31 : List (Nat × Nat) := [(3,225),(3,209),(3,201),(3,197),(3,195),(4,240),(4,232),(4,228),(4,226),(4,225),(4,224),(4,216),(4,212),(4,210),(4,209),(4,208),(4,204),(4,202),(4,201),(4,200),(4,198),(4,197),(4,196),(4,195),(4,194),(4,193),(4,192),(4,184),(4,180),(4,178),(4,177),(4,176),(4,172),(4,170),(4,169),(4,168),(4,166),(4,165),(4,164),(4,163),(4,162),(4,161),(4,160),(4,156),(4,154),(4,153),(4,152),(4,150),(4,149),(4,148),(4,147),(4,146),(4,145),(4,144),(4,142),(4,141),(4,140),(4,139),(4,138),(4,137),(4,136),(4,135),(4,134),(4,133),(4,132),(4,131),(4,130),(4,129)]
set_option maxHeartbeats 0 in
private lemma te_31 : checkCidEmpty 31 k_31 = true := by decide +kernel
private lemma cov_31 : CidCovered 31 := by
  refine cidCovered_of_forall 31 k_31 (fun p hp => ?_) te_31
  have hkeq : k_31 = (b_31_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_31_0 hp

private def p_40_0_0 : List (Nat × Nat × List Nat) := [(3,240,[0x8dcaa731230610,0x7b700ce41f3fe8,0x532107709113a4f,0x3b8aeb39b9a8476,0x10ea110]),(3,232,[0x102040810204]),(3,228,[0x102040810204]),(3,226,[0x102040810204]),(3,225,[0x408102040810204,0x40810204081020,0x4081020408102]),(3,224,[0x408102040810204,0x20]),(3,216,[0x0]),(3,212,[0x0]),(3,210,[0x0]),(3,209,[0x0,0x0,0x0]),(3,208,[0x0,0x0]),(3,204,[0x10])]
set_option maxHeartbeats 0 in
private lemma s_40_0_0 : checkBatch 40 p_40_0_0 = true := batF_sound (by decide +kernel)
private def p_40_0_1 : List (Nat × Nat × List Nat) := [(3,202,[0xc]),(3,201,[0x183060c,0x0,0x0]),(3,200,[0xc,0x0]),(3,198,[0xf5f14e486fb5639,0x8]),(3,197,[0x102042040810,0x0,0x0]),(3,196,[0x210,0x0]),(3,195,[0x6afa1cef00f548c,0x1e5c8d9e6acd97b,0x3d6aa76c1944ef8,0x98476521305755a,0x40810204ba,0x0,0x0]),(3,194,[0xc831960341864e7,0x5d44a33a9890379,0x102,0x0]),(3,193,[0x73e671e5c09c80c,0x20642cae95eaa9e,0xa3bb7eee71cf751,0xa01327654c739db,0x9cf99c797027b98,0xd00993b2a3baaa7,0x810204081025c4,0x10204,0x0,0x0]),(3,192,[0x3e6eb15a48bebb9,0x20408,0x0]),(3,184,[0x183060c]),(3,180,[0x2040810])]
set_option maxHeartbeats 0 in
private lemma s_40_0_1 : checkBatch 40 p_40_0_1 = true := batF_sound (by decide +kernel)
private def p_40_0_2 : List (Nat × Nat × List Nat) := [(3,178,[0xf7ea44388e81f59,0xa9a31bb2e79a718,0xd423b2891821957,0xb0ee79db494acdc,0xc]),(3,177,[0xfa003968c360279,0xd87c8c183061020,0x64e77c20803d67d,0x82d9c8319603418,0xe4085cd422bb190,0x541d46d6d377044,0x9b9a8023165746b,0x2144e58789e39b1,0x147bcb9eac41b2b]),(3,176,[0x63765cf34e30610,0x23167546f2af534,0x7dc895d390b98a0,0x9484c2bcabda33d,0x2e2691d]),(3,172,[0x810204]),(3,170,[0x810204]),(3,169,[0x408102040810204,0x204081020]),(3,168,[0x2040810204]),(3,166,[0x81022c]),(3,165,[0x408102040840810,0x204081020]),(3,164,[0x2040810210]),(3,163,[0xf90bb298b1f46e9,0x3e81fcc84b48c18,0x20408102387b47,0x204081]),(3,162,[0xe9d477c48ac738c,0x629159c4c813d16,0x2040812e])]
set_option maxHeartbeats 0 in
private lemma s_40_0_2 : checkBatch 40 p_40_0_2 = true := batF_sound (by decide +kernel)
private def p_40_0_3 : List (Nat × Nat × List Nat) := [(3,161,[0x9d07ac271830610,0x9b3aa39ad9f486f,0xbe04e4085cc5010,0x1067541f91096fb,0xf20e7b98a465732,0xba219ecc66eff6d,0xc3273dc4d0190b2,0x842ece418cb01a0,0x40812e2a51d94c,0x81020408102]),(3,160,[0x520d3bc6e2480c,0x81020f9c]),(3,156,[0x810]),(3,154,[0x60c]),(3,153,[0x3060c183060c]),(3,152,[0x3060c]),(3,150,[0x5a7cf80b4e77ee7,0xdcd40190b3aa4fa,0x1da23955aeb85cc]),(3,149,[0x408102040810]),(3,148,[0x40810]),(3,147,[0xf4876d977918159,0x8d72a088ef084ce,0xba9846573210531,0xa360ac6e309c60c,0x642cae8cebc91,0xf567ebd91c53735,0x8d6e57f8b5e4ed1,0x288b]),(3,146,[0xad4d24896327567,0x5d448109bb2a2db,0x57c0e57eb8f99c6,0x1528eac6240e6eb,0x17]),(3,145,[0x6c33eb023cf6467,0x5d44a32b990813b,0x4db509c60c18408,0x4620d6b5ceefcba,0x79ec8cf73148cae,0x13209f6d867d604,0xb9c7390b89a4756,0x4c2dce76e8eedfb,0x2e2691d948])]
set_option maxHeartbeats 0 in
private lemma s_40_0_3 : checkBatch 40 p_40_0_3 = true := batF_sound (by decide +kernel)
private def p_40_0_4 : List (Nat × Nat × List Nat) := [(3,144,[0xac8e8e7abee4610,0x42c]),(3,142,[0x19633899ec74c09,0x0]),(3,141,[0x40810]),(3,140,[0x10]),(3,139,[0x3060c]),(3,138,[0xc]),(3,137,[0x4889d2783db8067,0xdcc523b28990638,0x9438578bc237913,0x2e2a40c85d9509d,0x184]),(3,136,[0x10c782772e97069,0x0]),(3,135,[0x595443e58770d39,0x0]),(3,133,[0xf1f1e8b7480fba7,0x5c548190bb2a5d8]),(4,240,[0xc3f54a292e5c80c,0x684edc6100c1629,0x39b5e445b41f]),(4,232,[0x2040810204])]
set_option maxHeartbeats 0 in
private lemma s_40_0_4 : checkBatch 40 p_40_0_4 = true := batF_sound (by decide +kernel)
private def p_40_0_5 : List (Nat × Nat × List Nat) := [(4,228,[0x2040810204]),(4,226,[0x2040810204]),(4,225,[0x408102040810204,0x10204081020]),(4,224,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x810204081]),(4,216,[0x0]),(4,212,[0x0]),(4,210,[0x0]),(4,209,[0x0,0x0]),(4,208,[0x0,0x0,0x0,0x0,0x0]),(4,204,[0x0]),(4,202,[0x0]),(4,201,[0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_40_0_5 : checkBatch 40 p_40_0_5 = true := batF_sound (by decide +kernel)
private def p_40_0_6 : List (Nat × Nat × List Nat) := [(4,200,[0xc,0x0,0x0,0x0,0x0]),(4,198,[0x0]),(4,197,[0x0,0x0]),(4,196,[0x210,0x0,0x0,0x0,0x0]),(4,195,[0x0,0x0]),(4,194,[0xd325ca9e0c8e581,0x408,0x0,0x0,0x0,0x0]),(4,193,[0x5321c8085f84610,0x810204081023f64,0x408102040,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,192,[0xf3e068dc705c80c,0x8fdadc6100bb59c,0x61039086a7541f4,0xcf6edbe99765434,0x40810204081022,0x204081020408102,0x20408102040810,0x102040810204081,0x1020408,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,184,[0xc183060c]),(4,180,[0x102040810]),(4,178,[0xf09f1def8904b8c,0x57d2f1d718392a,0x87a5ddcd5591a8d,0x359b9029b10]),(4,177,[0xe6e30810203060c,0x9ab256fd739dd6b,0x9a07cb6e50b6413,0x108cea133901854,0xa6ec35ce])]
set_option maxHeartbeats 0 in
private lemma s_40_0_6 : checkBatch 40 p_40_0_6 = true := batF_sound (by decide +kernel)
private def p_40_0_7 : List (Nat × Nat × List Nat) := [(4,176,[0x1183060c1830610,0xd336f8b2ba1a8e,0x4b3461020408102,0x966bf631eddb90a,0x88c7ec63dbb7214,0x97d91f7fb39f809,0x3264d24ddefc19,0x1697a25ba3060c2,0x73ff92041a0baa4,0xca9afa4b2a41ad,0xf118567218c7840,0x24f359ee3b0]),(4,172,[0x40810204]),(4,170,[0x40810204]),(4,169,[0x408102040810204,0x81020]),(4,168,[0x408102040810204,0x40810204081020,0x204081020408102,0x102040810]),(4,166,[0x40810204]),(4,165,[0x408102040810204,0x81020]),(4,164,[0x408102040810210,0x40810204081020,0x204081020408102,0x102040810]),(4,163,[0x408102040810204,0x81020]),(4,162,[0x7d3453c7772648c,0x810204081020469,0x81020408102040,0x408102040810204,0x4081020]),(4,161,[0x83a30810203060c,0x75fb506b929c3f,0x63f6a0d725387f,0xad43de404e589a4,0x20408102040811f,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x0])]
set_option maxHeartbeats 0 in
private lemma s_40_0_7 : checkBatch 40 p_40_0_7 = true := batF_sound (by decide +kernel)
private def p_40_0_8 : List (Nat × Nat × List Nat) := [(4,160,[0x7183060c1830610,0x32ab18b5265475d,0xb8c204081020407,0x7e3c93858d73752,0x99f796cbda35ce1,0xbb3e3be2b46087e,0x8e3380fa0beaae4,0x7d18306104a0fa7,0x20fd60c55366af5,0x9921d48a71e7c90,0xc0b19ecb4b9b17a,0x3e9e38ce03e82f9,0x2bd7b438c184128,0x43d207328d35312,0x6e5e0012be4712,0x179902880b7c8e3,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x0]),(4,156,[0x2000810]),(4,154,[0x180060c]),(4,153,[0xc0030600183000c,0x0]),(4,152,[0x183000c180060c,0xc183060c003060,0x3060c00000]),(4,150,[0x96f89afafe63a7,0x42c8005ccf75caf,0xb381bbeb803536c,0x6a635dfd7]),(4,149,[0x408002040010,0x1]),(4,148,[0x20400102000810,0x102040810004080,0x4081000000]),(4,147,[0x101a4d842e3000c,0x88919c01abc1408,0xbe710a87fe40e12,0x13d4667d47ae273,0xf0d6fa9d07216e0,0x2c4f])]
set_option maxHeartbeats 0 in
private lemma s_40_0_8 : checkBatch 40 p_40_0_8 = true := batF_sound (by decide +kernel)
private def p_40_0_9 : List (Nat × Nat × List Nat) := [(4,146,[0xd336f892ee6d3b1,0x98f48c003060018,0x10807eaa37328f7,0x397ec87b769c384,0xfa4b46ada29a3,0xa9513852d80a7f9,0xfd5a34945d88918,0x968d5b4534672d2,0x911bee05be2c5f4,0x53fca800000250,0xad2a154a89c296c,0xf0f9fcdce0]),(4,145,[0xc00306001840010,0xc000000c183060,0xb90ce6a20942306,0xdda70e104201fb4,0x408100041fb21e,0x724081000000102,0x1fb0ff26478e33,0xfb2db9a8f69859a,0xa2d04ab24330231,0x46305edea46c5f7,0x47f125019a50bef,0x3c92950000007ce,0xa072cb32d5ab47,0xd203152a270a5fe,0x2f7545789fbac9e,0x128488df702df16,0xfe0a07241400000,0x152a270a5])]
set_option maxHeartbeats 0 in
private lemma s_40_0_9 : checkBatch 40 p_40_0_9 = true := batF_sound (by decide +kernel)
private def p_40_0_10 : List (Nat × Nat × List Nat) := [(4,144,[0x8a978851f090037,0xc2000810004093,0x60c183060018300,0x60c18306000000,0x444c0ae30600003,0x75c012224bfe140,0x4f20bf918181bee,0xfbc91bc204461b1,0x768dbeab1224100,0x4081020be,0x400002040810204,0x1e38aaf053e8c20,0x27af4f1097e5d,0x110b9d0a3e2f589,0xda0540000012839,0xaf8af9da36f97cb,0xb8c5f3aee0df771,0x329abe1c7ddb81a,0xceeb3e373705fa7,0xcba3ecde890001e,0x2ca849502e2a321,0x8c183081ab90999,0x9b4d0ee8b0361ab,0x84b381d23902017,0x26f667ae491b9c5,0xcd699a4ccf0f4d4,0xba190b8a7f84877,0xd12b935d680,0x81050a000000000,0x961a2bb732bfdb4,0x1c95f3a2ee3aa3b,0x77880d45e7aee49,0x125342]),(4,142,[0xeeef1adbd75c004,0x35512d]),(4,141,[0x8000840004]),(4,140,[0x408408000840004,0x2040800000020]),(4,139,[0x6000830004]),(4,138,[0x408306000830004,0x1830600000020]),(4,137,[0xce7eb3ee1bc4004,0x81020c200023f60,0x1060c18000000,0xc0000004081060c,0x10204183060,0xc18300])]
set_option maxHeartbeats 0 in
private lemma s_40_0_10 : checkBatch 40 p_40_0_10 = true := batF_sound (by decide +kernel)
private def p_40_0_11 : List (Nat × Nat × List Nat) := [(4,136,[0x934a710de05c004,0xff72240041c40c1,0x81082a52a553f8,0x420408100000004,0x40830810000020,0x20c183060000002,0x60c18306000010,0x2040810204083,0x830600000000000,0x183060c1]),(4,135,[0xeba3c9d7245c004,0x1c295c]),(4,134,[0xccfa3c7e543a5bd,0x9a3880000020408,0x86b97d91fb069e2,0xf8a2a95137825ba,0x19e30789df94]),(4,133,[0xcec46305dac4004,0x4081083f60,0x1020420408100,0x102040000]),(4,132,[0xfa44880f35c95c9,0x8d8080000020408,0x61bd7d8e2a077c1,0x25925f2fff3084d,0xb25c54790adc5f2,0x439d2d7291f2c82,0x7c98958f1000020,0x57f9296cef8f086,0x20408045ca62ec,0x810204081021,0x810200000000000,0x8102040]),(4,131,[0xfa4b2a41ad73ff9,0x4dd080000020408,0x7c8c7d91f7791f8,0x152193d0539de]),(4,130,[0x9c9a155a3082b8c,0x6c315742aee17d7,0x4df3919c97bdee6,0x408102041907322,0x1020,0x40462826780b9c0,0x6449be723390793,0xd4894668c18320e,0x4b117477b3bad0f,0x9075c5e699bddde,0x24bbd9d797df1])]
set_option maxHeartbeats 0 in
private lemma s_40_0_11 : checkBatch 40 p_40_0_11 = true := batF_sound (by decide +kernel)
private def p_40_0_12 : List (Nat × Nat × List Nat) := [(4,129,[0xaaa238fbf9dc80c,0x1403d2c6d585967,0x810204085deeba,0x204,0xb4472bdf8834eb8,0xf6fbef460c20495,0x8c75c83302feef3,0x24ab9ddc57611])]
set_option maxHeartbeats 0 in
private lemma s_40_0_12 : checkBatch 40 p_40_0_12 = true := batF_sound (by decide +kernel)
private def b_40_0 : List (Nat × Nat × List Nat) := p_40_0_0 ++ (p_40_0_1 ++ (p_40_0_2 ++ (p_40_0_3 ++ (p_40_0_4 ++ (p_40_0_5 ++ (p_40_0_6 ++ (p_40_0_7 ++ (p_40_0_8 ++ (p_40_0_9 ++ (p_40_0_10 ++ (p_40_0_11 ++ p_40_0_12)))))))))))
private lemma t_40_0 : checkBatch 40 b_40_0 = true := cb_app s_40_0_0 (cb_app s_40_0_1 (cb_app s_40_0_2 (cb_app s_40_0_3 (cb_app s_40_0_4 (cb_app s_40_0_5 (cb_app s_40_0_6 (cb_app s_40_0_7 (cb_app s_40_0_8 (cb_app s_40_0_9 (cb_app s_40_0_10 (cb_app s_40_0_11 s_40_0_12)))))))))))
private def k_40 : List (Nat × Nat) := [(3,240),(3,232),(3,228),(3,226),(3,225),(3,224),(3,216),(3,212),(3,210),(3,209),(3,208),(3,204),(3,202),(3,201),(3,200),(3,198),(3,197),(3,196),(3,195),(3,194),(3,193),(3,192),(3,184),(3,180),(3,178),(3,177),(3,176),(3,172),(3,170),(3,169),(3,168),(3,166),(3,165),(3,164),(3,163),(3,162),(3,161),(3,160),(3,156),(3,154),(3,153),(3,152),(3,150),(3,149),(3,148),(3,147),(3,146),(3,145),(3,144),(3,142),(3,141),(3,140),(3,139),(3,138),(3,137),(3,136),(3,135),(3,133),(4,240),(4,232),(4,228),(4,226),(4,225),(4,224),(4,216),(4,212),(4,210),(4,209),(4,208),(4,204),(4,202),(4,201),(4,200),(4,198),(4,197),(4,196),(4,195),(4,194),(4,193),(4,192),(4,184),(4,180),(4,178),(4,177),(4,176),(4,172),(4,170),(4,169),(4,168),(4,166),(4,165),(4,164),(4,163),(4,162),(4,161),(4,160),(4,156),(4,154),(4,153),(4,152),(4,150),(4,149),(4,148),(4,147),(4,146),(4,145),(4,144),(4,142),(4,141),(4,140),(4,139),(4,138),(4,137),(4,136),(4,135),(4,134),(4,133),(4,132),(4,131),(4,130),(4,129)]
set_option maxHeartbeats 0 in
private lemma te_40 : checkCidEmpty 40 k_40 = true := by decide +kernel
private lemma cov_40 : CidCovered 40 := by
  refine cidCovered_of_forall 40 k_40 (fun p hp => ?_) te_40
  have hkeq : k_40 = (b_40_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_40_0 hp

private def p_47_0_0 : List (Nat × Nat × List Nat) := [(3,284,[0x864db5f6b9cd685,0x18]),(3,282,[0x40810]),(3,281,[0x40810]),(3,280,[0x810]),(3,278,[0x3060c]),(3,277,[0x3060c]),(3,276,[0x60c]),(3,275,[0xa3903f2c01fa7f5,0x3060c183060c198,0x18]),(3,274,[0x3060c1830818]),(3,273,[0xb4a408c57db02a5,0xc1830610218]),(3,272,[0x30610]),(3,270,[0xc18])]
set_option maxHeartbeats 0 in
private lemma s_47_0_0 : checkBatch 47 p_47_0_0 = true := batF_sound (by decide +kernel)
private def p_47_0_1 : List (Nat × Nat × List Nat) := [(3,269,[0x9513a746bffaef5,0x26c60819ce70ab8,0x288]),(3,268,[0x1dfec46487d3575,0x4]),(3,267,[0x8102040810]),(3,266,[0x2040818]),(3,265,[0x8549bf6adbca6a5,0x2e4356cb2a866b8,0x204251]),(3,264,[0x9004e16aad2e585,0x212]),(3,263,[0x867757124423f45,0x5721f6696a25318,0x10885]),(3,262,[0xc18]),(3,261,[0x7c491b81ee84115,0xadb227450a3c0b0,0x20e]),(3,260,[0x207f09c1c2180a5,0x14]),(3,259,[0xef0e2cc2d915c5,0x3c436c99828530a,0x5feb])]
set_option maxHeartbeats 0 in
private lemma s_47_0_1 : checkBatch 47 p_47_0_1 = true := batF_sound (by decide +kernel)
private def b_47_0 : List (Nat × Nat × List Nat) := p_47_0_0 ++ p_47_0_1
private lemma t_47_0 : checkBatch 47 b_47_0 = true := cb_app s_47_0_0 s_47_0_1
private def k_47 : List (Nat × Nat) := [(3,284),(3,282),(3,281),(3,280),(3,278),(3,277),(3,276),(3,275),(3,274),(3,273),(3,272),(3,270),(3,269),(3,268),(3,267),(3,266),(3,265),(3,264),(3,263),(3,262),(3,261),(3,260),(3,259)]
set_option maxHeartbeats 0 in
private lemma te_47 : checkCidEmpty 47 k_47 = true := by decide +kernel
private lemma cov_47 : CidCovered 47 := by
  refine cidCovered_of_forall 47 k_47 (fun p hp => ?_) te_47
  have hkeq : k_47 = (b_47_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_47_0 hp

private def b_61_0 : List (Nat × Nat × List Nat) := [(2,771,[0x6cb0d8b2cd26e09,0x18d]),(2,643,[0x0]),(2,579,[0x913ed633e8ddd69,0x1a2])]
set_option maxHeartbeats 0 in
private lemma t_61_0 : checkBatch 61 b_61_0 = true := batF_sound (by decide +kernel)
private def k_61 : List (Nat × Nat) := [(2,771),(2,643),(2,579)]
set_option maxHeartbeats 0 in
private lemma te_61 : checkCidEmpty 61 k_61 = true := by decide +kernel
private lemma cov_61 : CidCovered 61 := by
  refine cidCovered_of_forall 61 k_61 (fun p hp => ?_) te_61
  have hkeq : k_61 = (b_61_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_61_0 hp

private def p_73_0_0 : List (Nat × Nat × List Nat) := [(2,900,[0xc]),(2,898,[0x10]),(2,897,[0xbb]),(2,896,[0xc2b6c6ba702304d,0x5c]),(2,774,[0xc]),(2,773,[0xc]),(2,772,[0xc]),(2,771,[0xc]),(2,770,[0xc]),(2,769,[0xc]),(2,768,[0xc]),(2,646,[0x10])]
set_option maxHeartbeats 0 in
private lemma s_73_0_0 : checkBatch 73 p_73_0_0 = true := batF_sound (by decide +kernel)
private def p_73_0_1 : List (Nat × Nat × List Nat) := [(2,645,[0x10]),(2,644,[0x10]),(2,643,[0x10]),(2,642,[0x10]),(2,641,[0x10]),(2,640,[0x10]),(2,519,[0xbb]),(2,518,[0x486fca5913264bd,0x48]),(2,517,[0xc]),(2,516,[0xc]),(2,515,[0x378c9a926d9270d,0x4c]),(2,514,[0xab])]
set_option maxHeartbeats 0 in
private lemma s_73_0_1 : checkBatch 73 p_73_0_1 = true := batF_sound (by decide +kernel)
private def p_73_0_2 : List (Nat × Nat × List Nat) := [(2,513,[0xab])]
set_option maxHeartbeats 0 in
private lemma s_73_0_2 : checkBatch 73 p_73_0_2 = true := batF_sound (by decide +kernel)
private def b_73_0 : List (Nat × Nat × List Nat) := p_73_0_0 ++ (p_73_0_1 ++ p_73_0_2)
private lemma t_73_0 : checkBatch 73 b_73_0 = true := cb_app s_73_0_0 (cb_app s_73_0_1 s_73_0_2)
private def k_73 : List (Nat × Nat) := [(2,900),(2,898),(2,897),(2,896),(2,774),(2,773),(2,772),(2,771),(2,770),(2,769),(2,768),(2,646),(2,645),(2,644),(2,643),(2,642),(2,641),(2,640),(2,519),(2,518),(2,517),(2,516),(2,515),(2,514),(2,513)]
set_option maxHeartbeats 0 in
private lemma te_73 : checkCidEmpty 73 k_73 = true := by decide +kernel
private lemma cov_73 : CidCovered 73 := by
  refine cidCovered_of_forall 73 k_73 (fun p hp => ?_) te_73
  have hkeq : k_73 = (b_73_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_73_0 hp

private def b_74_0 : List (Nat × Nat × List Nat) := [(1,771,[0xbb]),(2,768,[0xc07f798011d3105,0x18]),(2,514,[0x9fbd593bb62c945,0x14]),(2,513,[0x9db4ee76112eeb5,0x14])]
set_option maxHeartbeats 0 in
private lemma t_74_0 : checkBatch 74 b_74_0 = true := batF_sound (by decide +kernel)
private def k_74 : List (Nat × Nat) := [(1,771),(2,768),(2,514),(2,513)]
set_option maxHeartbeats 0 in
private lemma te_74 : checkCidEmpty 74 k_74 = true := by decide +kernel
private lemma cov_74 : CidCovered 74 := by
  refine cidCovered_of_forall 74 k_74 (fun p hp => ?_) te_74
  have hkeq : k_74 = (b_74_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_74_0 hp

end E19H3VAL_H2_2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro cid hcid
  simp only [sub2, List.mem_cons, List.not_mem_nil, or_false] at hcid
  rcases hcid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19H3VAL_H2_2.cov_8
  · exact E19H3VAL_H2_2.cov_11
  · exact E19H3VAL_H2_2.cov_19
  · exact E19H3VAL_H2_2.cov_31
  · exact E19H3VAL_H2_2.cov_40
  · exact E19H3VAL_H2_2.cov_47
  · exact E19H3VAL_H2_2.cov_61
  · exact E19H3VAL_H2_2.cov_73
  · exact E19H3VAL_H2_2.cov_74
