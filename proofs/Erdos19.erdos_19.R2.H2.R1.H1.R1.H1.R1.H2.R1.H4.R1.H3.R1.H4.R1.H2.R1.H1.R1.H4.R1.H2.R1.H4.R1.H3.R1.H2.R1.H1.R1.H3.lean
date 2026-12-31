import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-! Leaf H3 of H1.R1: VAL classification certificates for sub3. -/

open private getCanonH5 checkOneM0 checkCidEmpty CidCovered cidCovered_of_forall from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
open private get4 set4 checkWConfigFast com_initDeg com_calcAvail0 com_calcAvail com_decNeed com_dfsW forCands buildValidMasks edgesOfAdj popc12 mkBS BS BS.mk from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
open private sub3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

namespace E19H3VAL_H1_3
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

private def p_15_0_0 : List (Nat × Nat × List Nat) := [(3,120,[0xc]),(3,116,[0x10]),(3,114,[0x18]),(3,113,[0x7227ceb6db2581]),(3,112,[0xc07939658b501]),(3,108,[0x10204]),(3,106,[0x10204]),(3,105,[0x10204]),(3,104,[0x4]),(3,102,[0x10204]),(3,101,[0x10204]),(3,100,[0x4])]
set_option maxHeartbeats 0 in
private lemma s_15_0_0 : checkBatch 15 p_15_0_0 = true := batF_sound (by decide +kernel)
private def p_15_0_1 : List (Nat × Nat × List Nat) := [(3,99,[0x10204]),(3,98,[0x4]),(3,97,[0x4]),(3,92,[0x0]),(3,90,[0x0]),(3,89,[0x0]),(3,88,[0x0]),(3,86,[0x0]),(3,85,[0x0]),(3,84,[0x0]),(3,83,[0x0]),(3,82,[0x0])]
set_option maxHeartbeats 0 in
private lemma s_15_0_1 : checkBatch 15 p_15_0_1 = true := batF_sound (by decide +kernel)
private def p_15_0_2 : List (Nat × Nat × List Nat) := [(3,81,[0x0]),(3,78,[0x306080c,0x0]),(3,77,[0x4204080c,0x0]),(3,76,[0x10]),(3,75,[0x10204183060c,0x0]),(3,74,[0x20c]),(3,73,[0x20c]),(3,71,[0xc7395b4933b4c10,0x6d7df5b8fccb467,0x9862e040811b]),(3,70,[0x60218]),(3,69,[0x40210]),(3,67,[0x412e926138555cd,0x459cb33256cac68]),(4,120,[0x60c183060c])]
set_option maxHeartbeats 0 in
private lemma s_15_0_2 : checkBatch 15 p_15_0_2 = true := batF_sound (by decide +kernel)
private def p_15_0_3 : List (Nat × Nat × List Nat) := [(4,116,[0x8102040810]),(4,114,[0xc0c3030c18]),(4,113,[0xc610c610]),(4,112,[0x2753d34c6a58610,0x33ce4061818418e,0x72d2c761dbd97cb,0xdcb4a855b0a9e9f,0x18390a156c2a7a7,0x48323e84dde4b79,0x99e4db408d35698,0x8b3963b0edecbe5,0xd12231a8949653,0x60e4db399cda0fb,0xfa137792de4]),(4,108,[0x408102040810204,0x810204081020]),(4,106,[0x408102040810204,0x810204081020]),(4,105,[0x408102040810204,0x810204081020]),(4,104,[0x408102040810204,0x40810204081020,0x4081020408102]),(4,102,[0x408102040810204,0x810204081020]),(4,101,[0x408102040810204,0x810204081020]),(4,100,[0x408102040810204,0x40810204081020,0x4081020408102]),(4,99,[0x408102040810204,0x810204081020])]
set_option maxHeartbeats 0 in
private lemma s_15_0_3 : checkBatch 15 p_15_0_3 = true := batF_sound (by decide +kernel)
private def p_15_0_4 : List (Nat × Nat × List Nat) := [(4,98,[0x408102040810204,0x40810204081020,0x4081020408102]),(4,97,[0x408102040810204,0x40810204081020,0x4081020408102]),(4,96,[0x408102040810204,0x40810204081020,0x204081020408102,0x810]),(4,92,[0x0,0x0]),(4,90,[0x0,0x0]),(4,89,[0x0,0x0]),(4,88,[0x0,0x0,0x0]),(4,86,[0x0,0x0]),(4,85,[0x0,0x0]),(4,84,[0x0,0x0,0x0]),(4,83,[0x0,0x0]),(4,82,[0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_15_0_4 : checkBatch 15 p_15_0_4 = true := batF_sound (by decide +kernel)
private def p_15_0_5 : List (Nat × Nat × List Nat) := [(4,81,[0x0,0x0,0x0]),(4,80,[0x0,0x0,0x0,0x0]),(4,78,[0x81840c0c206080c,0x1,0x0,0x0,0x0]),(4,77,[0x1840810184080c,0x1,0x0,0x0,0x0]),(4,76,[0xc20408101830610,0x102030810184080,0x408108,0x0,0x0,0x0,0x0,0x0]),(4,75,[0xc183060c183060c,0x81020,0x0,0x0,0x0]),(4,74,[0xc183060c183060c,0xc183060c183060,0x204081020408106,0x10,0x0,0x0,0x0,0x0]),(4,73,[0xc183060c183060c,0xc183060c183060,0x204081020408106,0x2040810,0x0,0x0,0x0,0x0]),(4,72,[0xc183060c183060c,0xc183060c183060,0x204081020418306,0x20408102040810,0x81,0x0,0x0,0x0,0x0]),(4,71,[0x7225b21c2398c10,0xdb7c31006304216,0xcf58a188185d7ef,0x810204817af988c,0x986080408102040,0x10204081024c,0x0,0x0]),(4,70,[0x830608183040c10,0x183040c18304081,0x20408102040810c,0xc1820102040810,0x608040810204081,0xc18081020430,0x0,0x0]),(4,69,[0x20408102040810,0x102040810204081,0x204081020408108,0x20408108100810,0x408040840204081,0x40810081020420,0x102,0x0])]
set_option maxHeartbeats 0 in
private lemma s_15_0_5 : checkBatch 15 p_15_0_5 = true := batF_sound (by decide +kernel)
private def p_15_0_6 : List (Nat × Nat × List Nat) := [(4,68,[0x20408102040810,0x102040810204081,0x204081020420408,0x20408102100810,0x102042040204081,0x810204204080408,0x204081020102100,0x40810,0x0])]
set_option maxHeartbeats 0 in
private lemma s_15_0_6 : checkBatch 15 p_15_0_6 = true := batF_sound (by decide +kernel)
private def p_15_0_7 : List (Nat × Nat × List Nat) := [(4,67,[0xc9fca62048eee76,0x329f6872d93f0b0,0xf18c6060c18306,0xd6973134be18918,0x63d86a82e746b6,0xa724c7d08d5399,0x831eaad3a76c14d,0x8539263e846a9cc,0xa725569d3b60a6,0x14e4aad3a76c14d,0x8cc955a74ed829a,0x5392aa9cd0a7310,0x2b1d569d3b60a68,0xa994c4049f5582d,0xe0e95b5b2d65234,0xe3724bc7524cfc0,0x4ac5bef93338725,0x3fb9310127d560b,0x7f72762157dcbea,0xfee4ec42afb97d4,0x3a49d8855f72fa8,0xe5630647b122827,0x939865497966a48,0x8d258f9fce21bc,0x9124f0510c5802a,0x455082fb80a05f,0xc8927828862c015,0xf92a8417dc0502f,0x464e7835f6ea810,0xbc9cf06c00059f0,0x90f86d27048a81,0xeca83f22046b362,0x3c13890de74eca1,0xa3bf2e2bde2e6d,0x42c3463683820f5,0x63b0d18da0e083d,0x75498ec30f3bf79,0xbad55a3d6aa7cb7,0xbce4bc7c39e6a6c,0x58eaaa6561e6107,0xdd5263b0c3cefde,0x2c75568f5aa9f2d,0xeea931d861e77ef,0xdd52ab47ad54f96,0xbaa5568f5aa9f2d,0x1022ad1eb553e5b,0x80bbf3ae1020408,0x621a4d82b6b653f,0x13ba49e49880923,0xae0f837d3b10ab8,0x97eaa9c24bcb188,0x2fd55384aaa72b5,0x5faaa709554e56b,0x71bb5bf2aa9cad6,0x9dd24f24c191ebb,0x4081021d8855c0,0x204181020408102,0x20418306040830,0x563d83060c50081,0xd58c48365f9d953,0x56d3120d97e7654,0x1f756cebac3177c,0x2b695e9104f688c,0x56d2b675d618bbe,0xada56cebac3177c,0x344ad9d75862ef8,0x895b3e633a0adb,0x8a0b21533794838,0x298f62c18b162c1,0xca6311cf2d19e7f,0x6dfcc473cb4679f,0xb86d5b3c385b470,0x36fe57a6dbdb745,0x6dfcad9e1c2da38,0xdbf95b3c385b470,0x6212b67870b68e0,0x2aa56ce9f234cc1,0x1f4d820270d8,0x0])]
set_option maxHeartbeats 0 in
private lemma s_15_0_7 : checkBatch 15 p_15_0_7 = true := batF_sound (by decide +kernel)
private def p_15_0_8 : List (Nat × Nat × List Nat) := [(4,66,[0xc183060c1860618,0x183060c183060c0,0x20408102043060c,0xc0408102040810,0x1020c0810204081,0x810204183060418,0x3060c18301020c0,0x83060c183060c18,0x183060c1])]
set_option maxHeartbeats 0 in
private lemma s_15_0_8 : checkBatch 15 p_15_0_8 = true := batF_sound (by decide +kernel)
private def p_15_0_9 : List (Nat × Nat × List Nat) := [(4,65,[0xc183060c1840610,0x4fd00d7252e4430,0x68e2b6ef2b6c188,0xfbe1017cb102042,0xa17d68b6342428,0x2da05492ba3ceaf,0xe8229faf46c9882,0xdf0b700b0bd3b0e,0x9cf9a26f5124bcc,0x6dced2843d4aaa7,0xdf0b700b0bd260f,0x9cf9a26f5124bcc,0xf93e715204aaa7,0xae78a6d12e925e4,0x73bf01b2f8e7618,0xb8be8d5a5f24ec2,0x44ff0605564e772,0x513fc1815597c15,0xa27f8302ab21f05,0x6e65ba1bff43e0a,0x3074883938925c2,0xc7d1ae9f832a842,0x717d1ab4be4e76b,0xf7b416d3e31cee5,0x408102040902ecd,0x100810204081020,0x204181020408102,0x604081020c1830,0x41b50a040204181,0xc4084f66ab9cb8d,0x8f0722751f23b04,0xb26208b681524ae,0xf4ec3ba08a7ebd1,0x92f337c2d60ce1,0xd2aa9e73e671e5c,0xf497903e4f847cf,0x92f337c2d60ce1,0x12aa9e73e671e5c,0xa49787956af9914,0x81d862b8cb4c953,0xbd0620408102142,0x5c6779ee38b908a,0xc95297700706bfc,0x74f5abc91b0f618,0xf659caf46c87ebc,0x24395b3a7c8d3b,0x5ad62eb4fd0f0ab,0x521dca6a3036024,0xa43b93e9947cbbc,0x487727d328f9778,0x5cdc0fa651f2ef1,0x326d080bdeec69a,0x12ec4e92903f62,0x13e57dd09d])]
set_option maxHeartbeats 0 in
private lemma s_15_0_9 : checkBatch 15 p_15_0_9 = true := batF_sound (by decide +kernel)
private def p_15_0_10 : List (Nat × Nat × List Nat) := [(5,112,[0x499740471840610,0x873a7c927b61497,0xb722d87c67ca7ef,0xe57aaba0420cfc5,0x944e814d9c8011f,0x2893a64848e50b5,0x7f80e791db85f23,0x9826babaed422bd,0xdc4ef35ddbacea,0x1648e4d71265852,0xc88b0a0f60b6242,0x90023fcaf6c4842,0xba04adae9d029b3,0x5667e893a05366f,0x96b5fab2e80d256,0x151f5e7af67]),(5,104,[0x408102040810204,0x20]),(5,100,[0x408102040810204,0x20]),(5,98,[0x408102040810204,0x20]),(5,97,[0x408102040810204,0x20]),(5,96,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x2040810204081]),(5,88,[0x0,0x0]),(5,84,[0x0,0x0]),(5,82,[0x0,0x0]),(5,81,[0x0,0x0]),(5,80,[0x0,0x0,0x0,0x0,0x0]),(5,76,[0x40610,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_15_0_10 : checkBatch 15 p_15_0_10 = true := batF_sound (by decide +kernel)
private def p_15_0_11 : List (Nat × Nat × List Nat) := [(5,74,[0x3060c,0x0,0x0]),(5,73,[0x3060c,0x0,0x0]),(5,72,[0xc183060c183060c,0x4183060c183060,0x204081020408102,0x102040810,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(5,70,[0x408102043060c10,0x0,0x0]),(5,69,[0x408102042040810,0x0,0x0]),(5,68,[0x20408102040810,0x42040810204081,0x204081020408102,0x81020102040810,0x102040810204084,0x840204201020408,0x1020420408040,0x0,0x0,0x0,0x0,0x0]),(5,67,[0xf96c0bdb8ab7a17,0x4ee3cdf3af96aa6,0xb2d79a5afca9639,0xf0b6a50d782c729,0xd44f7b08ad42e35,0x982691f2fc3367,0x2af840a62029708,0xff622cae2ec331f,0xfa38c45ddb36f85,0xc557959e5b3f381,0x30accd4769c3983,0xafb10b8b4c3a454,0x7167c4d5ee118b5,0xd0222c8fecd86b8,0x1ef34e81624d84b,0xf60d2924ed3096f,0xd385436495530c1,0x2040810636c9e38,0x40962c18b010,0x0]),(5,66,[0xc3060c18303060c,0x43030c0c3060c0,0x204081020408102,0x60c18102040810,0x102040810204083,0x60204301020408,0x3060c1808102183,0x40860c183060c18,0xc3010c0c081020,0x430606,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_15_0_11 : checkBatch 15 p_15_0_11 = true := batF_sound (by decide +kernel)
private def p_15_0_12 : List (Nat × Nat × List Nat) := [(5,65,[0x3ae5c810203060c,0x15a365d319943cb,0x542a8e297fe5e65,0x8d975a44c192d97,0xaa36ea0d225e236,0xe8ed5f87dd1d390,0x85b6645c91d9219,0xf63017c73286202,0x480ec161c606cee,0x92fde82ff828edf,0x54390450f062dda,0x32e28d95bd1f610,0xe4186b40c5dc61b,0xda3656f47d84150,0x42a8f04b98c8165,0x6cd445aa4279937,0x55befedcbf48d38,0x8dc5651376c963a,0x5b6f2297e268995,0xe4613b7c2523b64,0x37664a312fa1852,0xa5213c246dc2c28,0xa46f26d33409704,0x9c610aa7ec908ca,0xb8ee8be97593cc3,0xd97bd4629139c62,0xffb0277db523bd3,0x7c0df6d91d8130f,0x358f0059cc7616d,0x92dbfa8dcccc490,0x7745e592d0974,0xd51a6f430d6edf8,0xbb718415457c4c6,0xc25e8111644fb7,0x5b2b7a3ec14bcb0,0x35a062ee2ae3b61,0x2b7a3ec14bcb00c,0x2b1abf3f778691b,0x9846b004b2c25a1,0xba17b7eef064115,0x9a366e3dabfe0a3,0x4081020445da33d,0x40810204081020,0x204083060c18102,0x20408102040810,0x108040812850201,0x40810204081008,0x81020408408102,0x9bf277198e12e0c,0x541828056ddc5d4,0xb58837a153ef384,0x8feff612dee1666,0x34fe95dce6973f3,0xa186ad00cf19eb,0xe281b937483e502,0xc1618514d4bdca,0x7bd516fff6e02e3,0x316ed497ef413d9,0x22bb0dd20e22878,0x62baa6e2144ba52,0xd835ffeec7d3367,0x6bffdd0aa3b374,0x75427a154766e9b,0xc1830aee7f7169e,0xab6ab0f07e03060,0x2e89e3689427ea6,0x2889398e98b9988,0xdf43aff69d5220f,0xf05b6099500cb8,0x6c89427ea6ab6ab,0x51c72169b087085,0x310ba5cc6907838,0xcf247580a7bdce1,0xcbf526e575f8670,0x7a9430ecc5aaf27,0x52d83011fcd52da,0x3d7c6260b0fa0d4,0xeef050372dd9632,0x6bebfe0a3ba17b7,0xb7989206b66b73b,0x8e1f94367dd2935,0xd8ce6eb80abaca8,0x1ae13ec0a4b7798,0x270091729b53352,0xe6004e34a376561,0xc009c6946ebe59e,0x48b94da997cb3dc,0x830804e12b09380,0x1446f94810c5871,0x5bbbf10eeb949d4,0x6406f8d0b518d3a,0x5351aa039311310,0x7e38ffc866223c7,0xc71ff90dcd0508f,0xc01709b9a0a11ef,0xa47208ba4f3d3c8,0x4c44c44566c9ed4,0x8d3a614892860f3,0x5051cd794f278a1,0x4a56ad471d69327,0x5e7034eca72c517,0xce069d94e58dcd0,0x492d4b6099b9a0b,0x131121a])]
set_option maxHeartbeats 0 in
private lemma s_15_0_12 : checkBatch 15 p_15_0_12 = true := batF_sound (by decide +kernel)
private def b_15_0 : List (Nat × Nat × List Nat) := p_15_0_0 ++ (p_15_0_1 ++ (p_15_0_2 ++ (p_15_0_3 ++ (p_15_0_4 ++ (p_15_0_5 ++ (p_15_0_6 ++ (p_15_0_7 ++ (p_15_0_8 ++ (p_15_0_9 ++ (p_15_0_10 ++ (p_15_0_11 ++ p_15_0_12)))))))))))
private lemma t_15_0 : checkBatch 15 b_15_0 = true := cb_app s_15_0_0 (cb_app s_15_0_1 (cb_app s_15_0_2 (cb_app s_15_0_3 (cb_app s_15_0_4 (cb_app s_15_0_5 (cb_app s_15_0_6 (cb_app s_15_0_7 (cb_app s_15_0_8 (cb_app s_15_0_9 (cb_app s_15_0_10 (cb_app s_15_0_11 s_15_0_12)))))))))))
private def k_15 : List (Nat × Nat) := [(3,120),(3,116),(3,114),(3,113),(3,112),(3,108),(3,106),(3,105),(3,104),(3,102),(3,101),(3,100),(3,99),(3,98),(3,97),(3,92),(3,90),(3,89),(3,88),(3,86),(3,85),(3,84),(3,83),(3,82),(3,81),(3,78),(3,77),(3,76),(3,75),(3,74),(3,73),(3,71),(3,70),(3,69),(3,67),(4,120),(4,116),(4,114),(4,113),(4,112),(4,108),(4,106),(4,105),(4,104),(4,102),(4,101),(4,100),(4,99),(4,98),(4,97),(4,96),(4,92),(4,90),(4,89),(4,88),(4,86),(4,85),(4,84),(4,83),(4,82),(4,81),(4,80),(4,78),(4,77),(4,76),(4,75),(4,74),(4,73),(4,72),(4,71),(4,70),(4,69),(4,68),(4,67),(4,66),(4,65),(5,112),(5,104),(5,100),(5,98),(5,97),(5,96),(5,88),(5,84),(5,82),(5,81),(5,80),(5,76),(5,74),(5,73),(5,72),(5,70),(5,69),(5,68),(5,67),(5,66),(5,65)]
set_option maxHeartbeats 0 in
private lemma te_15 : checkCidEmpty 15 k_15 = true := by decide +kernel
private lemma cov_15 : CidCovered 15 := by
  refine cidCovered_of_forall 15 k_15 (fun p hp => ?_) te_15
  have hkeq : k_15 = (b_15_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_15_0 hp

private def p_27_0_0 : List (Nat × Nat × List Nat) := [(4,240,[0x7ac60107af94204,0xeec8f35d2df6c0,0xfb748ea354a29fe,0x2c4284097ebf2b8,0xa81c02b70ea6a85,0x2a3f7ea808e6f70,0x528a7f83b8d05ae,0xfae42ce25609635,0xcfc4d0381881423,0xeec42bdc6cac17d,0x1dd91e6ba52fb57,0xc44c5aaca9453fc,0x1a84081307485d8,0x48b5c4f7aba7248,0x55acf2b40ac5ea8,0x90b389c7ba0158c,0xeab977e40d2afeb,0xd07149e25f5fcbc,0x47e5aa]),(4,232,[0x0,0x0,0x0]),(4,228,[0x0,0x0,0x0]),(4,226,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,225,[0x9741b80e3194204,0x56288e6922e112d,0xdd751f23549c341,0x183a840987355d0,0xae9c02ab43d5143,0x32e640c67adaa24,0x650dd7796336d46,0x7fa20eec2a03479,0x3dd06e7945284a9,0xc50269a314204c5,0x7fcccedadf9ccd8,0x8465fa1208c7e93,0xb4a36a4e31e2540,0x12464b9a79d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,224,[0x9dbd368bb80ce84,0xde6f92cfd635731,0x1d81,0x0,0x0,0x0,0x0]),(4,216,[0x408102040810204,0x40810204081020,0x1020408102])]
set_option maxHeartbeats 0 in
private lemma s_27_0_0 : checkBatch 27 p_27_0_0 = true := batF_sound (by decide +kernel)
private def p_27_0_1 : List (Nat × Nat × List Nat) := [(4,212,[0xe5994af483ac0f5,0xa30bbb1d2ea70b7,0x7026901d6b49481,0x5027503bbae015,0xee14dc8355bf5ff,0x6e1b8924a4199fe,0x53720d570e699f4,0xa4925a90667fbb8,0x4a6252014083b51,0xe4adda2b6c2b2c,0xe147f4ef5962eb7,0x2b923e67bb69ecd,0x6156fdf11f6809c,0x604f50aacecd1e9,0x9aa316010f9acb0,0xd34a5c631ffa708,0xb363eb2d9a4b9d3,0x967846f69594371,0xf9f7c553a5feab6,0xf0121e36501e239,0xd941e2c496a223e,0xee87583573cffc2,0x882b1fcf5f7352c,0xa946fb0f6b96aff,0x47097048132042])]
set_option maxHeartbeats 0 in
private lemma s_27_0_1 : checkBatch 27 p_27_0_1 = true := batF_sound (by decide +kernel)
private def p_27_0_2 : List (Nat × Nat × List Nat) := [(4,210,[0x6a102040810204,0x1703daeadefe15b,0xdfb010478bbee8f,0xa28e8e4d71692b2,0x4d52f6e107ab954,0xd466358483c2b84,0x177968ce59d4837,0x3567f0434290346,0xc3ecbc28485fab2,0x9c1525c0f6baa0f,0x868ab18ad4dec4c,0xea1308942388b93,0x48333fddb7bd5d0,0xca9cd23fd10075,0x27ab252d1cd9423,0xa6e4164227ac5ae,0x3a469cf5ad8316b,0x5fb1986928e0138,0xee990811c9cf62e,0xb2ae4b17ba9521a,0x55fc79265325ead,0x42de2d28ad3e160,0xb64355a28408102,0x7dd3285c0f5bafb,0xbfdd62419bb9e1f,0x88f5650dc331ef4,0xbeaa1e7c6f8f8ec,0x84c39c0109d95f7,0x4371b363ea963c4,0xbc4ac97eded4959,0x4d2a26abd34dafe,0xe88245cd0811cbc,0x201d4bae633bacb,0x5b0c351c02708ff,0x3c28b0bc6f8f5e0,0x5858410ee887123,0x91fcf96f62b46a,0x1c5ef6a10a8ca84,0x7aeb05beffd572c,0x4616cd7950837d8,0x58eb5b0a879bdb9,0x1b3f230df])]
set_option maxHeartbeats 0 in
private lemma s_27_0_2 : checkBatch 27 p_27_0_2 = true := batF_sound (by decide +kernel)
private def p_27_0_3 : List (Nat × Nat × List Nat) := [(4,209,[0x1a9acaa98b057a5,0x2182f03e8e59eb8,0x4081020408122d,0x204081020408102,0x51576b46d168a10,0x8642d7c347170ab,0x82cf4a3c84e06a6,0x327dd8bd5496f2b,0x2f61175b873596b,0xec22eb6319917df,0xacde2c63322fbe5,0xe6d5594f92a6fdb,0xab85fce7b5296d,0x970782220af4807,0x905a3cba5683da4,0x3d7a5703c820e5a,0x758544c51b78b5c,0xccd7484bcfd0b16,0xdc6df210f4d6ae0,0xe53631101e90094,0x4ae5315d7319b6,0x94b9687ae5e2335,0xab77e1585e310a6,0x8102624e143be6,0x91b0c43996422a5,0x93da17fc5da00b8,0xadc7bb89009717,0xd742c60b6f29059,0x7e21b6b10dc2d54,0xc436d621b28538d,0x86fddf5650a71af,0xf69caad08f070fc,0xc31b5c226b236e2,0x456b844a11c45c9,0x81231f5ace8ce06,0x927682c18542040,0x304aa78aae25177,0x4e6635840f18c,0xcb4eaeb56e6845e,0x8d48552f01bbc63,0xabdae07a8777a37,0xb055aa41347dd36,0x8feb8bdaa32503,0x374b8730cec73b5,0x9ac5b4805c0c0a9,0xd3e1d1c8c4062f,0xcd7f8a6825caaf2,0xcbecbe42048ba6c,0x388b0c5d3666bed,0x189d55ff356133e,0x909125a7eb7dfbd,0x9350708bb81ec26,0x7fa3f4b4895dba,0xfe7f4952b15b765,0x4cf6bdc99dcca02,0xdb949cb42048bda,0xa42470c5d3bcda5,0xfb58d55ef13599c,0x8e4b125512f0818,0xa127c2744474731,0x9a78132ca7f7c10,0x3b95de5c68e9954,0x408102040810239,0x1414410caa1020,0x20de691526fd7d5,0xf29d43c4a51d34f,0x4c5cb558b9bf581,0x4e6baab29f254e0,0x5e170f5df39d3c,0xc1c9046aad89900,0xc58b8e680f872bc,0xa20640699c79b53,0x8078a00f84f9c88,0xab6fe29e1dbb7d4,0xd2d31e32b82fab0,0x6fa0eeda9de5c29,0x1355763bdbb7ee0,0x5d42040811cd588,0x2e1ec1550c6733a,0x840f18c3000260e,0x792ebd7d93ff349,0xe56bc219c1b6ab6,0xaad8a5c4c6a953e,0xc64b84acaa9046,0xaa29000b75c1df8,0x9efcbb0d2feb8bd,0x19b908112654bb5,0xccb178329627b4a,0xb564453049cdecb,0xaae99a23ce5196d,0xbb40705fa4bb9cc,0x66c7472daa42048,0xbbddde19ec5df6f,0x7bbbc33d55eb56a,0x218e508abd6ad57,0x98b2d9f788c183a,0x69528e9d4dcac4a,0x48e0d654f4748e6,0x508703aa1f884ed,0x290bda04ee92b55,0xd405bcdef4289a6,0x26888494e155ba,0xa10204081026099,0xce84858ce58fe13,0x14ac3b463b90811,0x3be3cd5872403dc,0xc1c962a104eee58,0xad6f253eab225c1,0x3c12cfb407d577b,0xe658fe7afb9a9dd,0xbada531b7f15951,0x5bad3ef88590360,0xa82a81d14fa7cdd,0xada7438f4ce30ab,0x9d])]
set_option maxHeartbeats 0 in
private lemma s_27_0_3 : checkBatch 27 p_27_0_3 = true := batF_sound (by decide +kernel)
private def p_27_0_4 : List (Nat × Nat × List Nat) := [(4,208,[0x96bdb4258a10204,0x8f027b5161029f9,0xa185cf2901ca1b0,0xf766841bfd0f9f8,0xe8572d5af1eb0da,0xb0814fccb5eecf,0x43b53ed84c21dbc,0x63a4f2bbe4713d,0xd860f4c606a1021,0xab27a4131480e50,0x8a15ff7a8e08aa4,0x18eab951bfd0f9f,0xace9081d4642bb6,0x408d9cacf53e26a,0x9fab41bae0c55e8,0x675ab5a91206d72,0x2e6bd9d54b8aaba,0x71ae34508120df1,0xbc273306f897362,0x99256388ef742fc,0xf423f979386b455,0xa37f934b953cc64,0x5d33ad5ad489036,0xf89736271ae3455,0x47521b22840906,0x3adbe2e56ea1ed8,0xfea83f68]),(4,204,[0x230170684f1e885,0xe447a76d3a80018,0xb7888a1c9c0f435,0xf111439318cf2f8,0xced9e96319e5f16,0x1a3403768bb9162,0xc2b9208321f35af,0x96156fe10e218c6,0x9476848e4719f47,0x34f659693f28eaa,0x6855842e8000030,0x71a96807319dd61,0x43857320e9a4c92,0x2fa383696d8931c,0x65018a2d7108ad6,0x4073d7e81947935]),(4,202,[0x8102040800004,0x10204081000,0x204081020408100,0x400000000810,0x100000010204000,0x10204081020408])]
set_option maxHeartbeats 0 in
private lemma s_27_0_4 : checkBatch 27 p_27_0_4 = true := batF_sound (by decide +kernel)
private def p_27_0_5 : List (Nat × Nat × List Nat) := [(4,201,[0x6cf3ccfc0fc6345,0x7c0f24db2280018,0xe30bef9f5c0f584,0x617df3eb18cf41d,0xf778056319e83bc,0xdb902b7698d7ae1,0x4000bfc05d09be5,0x95dd22de755c21,0x6e48e743a68c2e,0x664d5d895104d20,0x2e0c9dd7fccb42c,0x81020408022d1b,0x400000000000004,0x40810204081020,0x1020408102,0x408102040810,0x2040810204000,0x810204081020408,0x8102040,0x408100000000000,0x20,0x20400000,0x400000040810,0x102040810204081,0x810204081020408,0x1020408102040]),(4,200,[0xc8786d66dac1a80,0xb98164237a3d738,0x4080000008b8e1,0x204081000408102,0x2040000,0x2040810204001])]
set_option maxHeartbeats 0 in
private lemma s_27_0_5 : checkBatch 27 p_27_0_5 = true := batF_sound (by decide +kernel)
private def p_27_0_6 : List (Nat × Nat × List Nat) := [(4,198,[0x6d311d76e505d55,0xe1a82561e280018,0x13964c125c2af28,0xa9974d2b0840b72,0x1087d63153ff5e,0x8f49eb768bb8cd7,0x724e93b6342,0x419060e32d71a0,0x8320c1a88d975c9,0x4479bfe4aceb920,0x1854ee5149892d4,0x3d6801d6ae4e7b1,0xe7323f95855bf84,0x4463f2c7d4b9cca,0x98965c1d26a633f,0x47eb18adf3292a5,0xb56108955361de5,0x3faf4dc2ad0bec,0x9a8cd020a800000,0xd4a00000c401a5e,0x3526ea4230e6fad,0xb98ceeb2fa20917,0x7009c23fc80752e,0x2b1f68e92000004,0x7b942e1528eb4a9,0xecf7ca8e0da5b63,0x5eb3520cc059ebf,0xeadada5732ff0cb,0xee5c90417d1b420,0xa8b8350f69a7549,0x1bfd2e02025245e,0xda2b702609f94f5,0xd6c4645ee6f48ad,0x5b])]
set_option maxHeartbeats 0 in
private lemma s_27_0_6 : checkBatch 27 p_27_0_6 = true := batF_sound (by decide +kernel)
private def p_27_0_7 : List (Nat × Nat × List Nat) := [(4,197,[0x632788f00df4975,0x1ad8e36a020a4b8,0x36929af7f7a56fe,0xf25e1950ce2dfe7,0x49b75,0x856c6641c926a00,0xc38fa379ad970b4,0x90fedd5bbae251a,0x9da0b061520b1c3,0xc5b0ce8b8945de4,0xb74191482c401bc,0xad06ad5c2e9ae06,0x7895c2346277dd2,0xeb806cf3b61702,0x562ceb263f993c3,0xcf23df08647fc8d,0xbc06ef17f9a1b9a,0x7c74e3c9ab2c954,0xdaf57dfdc7a8b3f,0x510146e64bd5cb2,0x5deff45172c5a3d,0x3f0a00000491465,0xe16317644b1454c,0x2b9c643ea080e8e,0x61900f37359b4dc,0x783c204aee55e15,0x6691bfe302affb1,0x2aa7629ad585572,0x3001e97a9fac2de,0xd0c6a0000049603,0x6d48254ac15ef0,0x7ab99c4383e514b,0x11c07a695632ddb,0x3bc0f3014220042,0x23490dff88c2d83,0x3ba71e31d31157,0x7e8a02e905404f8,0x207f3548a93450c,0x9fbeeab910137d4,0xc80a64ae74ebbbb,0xf3f8d70e6906040,0xcac9033ac11b5e,0x8d59436b69059f4,0xcafebcb11f7bb88,0x70b5bdcd760ee16,0x9a1ea44ea69e1c9,0x9c2c12d83eeb8ab,0x17b63669fff8583,0x60788feeec92206,0x20fe2a67855261d,0x76a8f,0x14f96aa00000000,0x96dfd717ba439d1,0xad1ae18d5d38f8b,0xfa583abe47f97d5,0x1870592cece31f,0x0,0x8c87d4184344728,0x9e3aa2643e68573,0x6480a0000000e71,0x255cdb1d49bc57,0x32a4d51cfc94b2d,0x6187b415158d96,0x183074431ca0000,0x1fd28eca01b3ef1,0xc5785960d5981a4,0xe7e3ab7698d7ae2,0x92b5c0d48e1ff32,0xc6a62914b217b72,0xd5fcff2f5afc3f4,0xe11958cd972e93e,0x3803506b71ba88a,0x6a0d6e3751159,0xdd7e235ff4beb27,0x59ab6e6e62943b7,0xfa6bed1252bcf21,0x2f3c9c8b5bb9644,0x4bf1b32adda6098,0x12060c60deffe61,0x55d7caaff9ad29e,0x9db555c2417622c,0xd4b3f10e75bfef2,0xe5ba4175b4cd3ad,0xbb56a4cd97e294c,0x4e964c0e077e0ca,0xc29eec72705a297,0x915468f607f6a92,0x260bcf2722d5246,0x6b0e28552ab7698,0x36dfb79a56e931e,0x3474fa8a91f423d,0x7fcb5691])]
set_option maxHeartbeats 0 in
private lemma s_27_0_7 : checkBatch 27 p_27_0_7 = true := batF_sound (by decide +kernel)
private def p_27_0_8 : List (Nat × Nat × List Nat) := [(4,196,[0xf7141c137b2fef5,0x7888a09d4000003,0x1824f72c62ea623,0xbbcf2d738c8786c,0xf09b2abf6fe9057,0xbb362e997725652,0xaaae4cc8135535b,0x85de28becc6fcd,0x7d1b5dbdbbc8a8,0xacd96e16ab29559,0x19fb3d833d3ac29,0xeb5ef8453f5ce85,0x26e76a0002ae965,0x294e60e93cfc8e3,0x4a165d624bdb,0x6972a798c9e8000,0xe7535208046ff2,0x28d03ad55e43139,0x603eb2e5e250cd2,0x8eab44f2d5de36b,0xd42b75a7a527ee8,0x85403712731fc47,0xdd986151f74fdd])]
set_option maxHeartbeats 0 in
private lemma s_27_0_8 : checkBatch 27 p_27_0_8 = true := batF_sound (by decide +kernel)
private def p_27_0_9 : List (Nat × Nat × List Nat) := [(4,195,[0xa299dc910d75a84,0xc36ac6466225c12,0xb41bd59046b85ab,0x126d6f,0x895d9a0e172a800,0xca9dff94204c2ff,0x48e70ae251ac392,0x1386920b5fd3c38,0x9fab820c44e02c0,0xd564f843a132efc,0x4e1ab41774c1594,0x8c8259f90a226ee,0x8ae167a9f564204,0x649054e312cff7d,0x22b2af3d5ab5fcf,0x57a764eaed87cb8,0x20000020bede3ed,0x2ec8eb46b42de54,0x7bb7899aa1ebac6,0xaed3ccc34a397f5,0xe2023178509174d,0xf2e339090beb98a,0x1f04a936ae51570,0x355526d3140e5ad,0xcac175ab5d6316a,0x43ae7df36d43e4,0x0,0xa3c53eb6a3b5140,0x945303508102105,0xe8d4ca4168f1507,0xfd9703e8463668,0x7ba8e05eca973ae,0x75c0fa118d9a37d,0xa3817b2a5ceb384,0xa13a5d1824a85b4,0xfe1a5ade6573fd6,0x18d0103f9d2b2c5,0xe75fc11237059df,0xd1fad4204090bca,0x2782cfd864606ec,0x7a585e5aa4f78d2,0xeb3e0133e2d1ae5,0x676b69c85d46cde,0x9b9ec4ec1529091,0xb48916284000004,0x90002548ff926c0,0xbfd4a91ff24d816,0x6a103b4335c6aad,0xbf9c8727e0afa4,0x648e34794204081,0xe1e165ae1cd81e5,0x141089201352b8c,0xda42b1737c9f99a,0x3795bb4db8babe8,0x4261ab3f2276eef,0x5f7f49d460c2aa9,0x974c71c07f19c2c,0xcfc89dbbbcde561,0x33c93d7d962b86a,0xded5f38a6570f5b,0x7a8408102399971,0x9c2d6f73621aed8,0x187d2e022de2b1b,0x13f73261780feb,0xf00f3661d266163,0xeea9d49cf1e4d08,0x5ca074985058c15,0x3c380b3e2b65f58,0xc39e995d6773c32,0x7b921021030d2ac,0x2962ed002e01d07,0x2876053de56fa41,0xed51e41f30704c,0x0,0x0,0x0,0x1f9500000080000,0xc4b81ebdc725787,0x230ffdeb5a9e556,0x0,0xd54ce9d47140000,0x400000000462ec5,0x16ae63335ba60b5,0x9c8eb98bb0a1026,0xb84b6ae0d70c6ae,0x39b5a1e,0xe43fd2100000000,0x22f075dc17c,0xdfa1a41008dd400,0x229e150810239b4,0x5e4cb0749e848b7,0x5c560e52c1a08ee,0x2aca1663bf9959,0x5c0c7697b61851d,0xfe8030170b8f072,0xcf58706e584958a,0x1f,0x60dede602840000,0xa77bdee517038bb,0x14000003fc7cca7,0xc1d5de9ed6eb17e,0x80f8197169d482,0x81020408102044,0x4d6267350810204,0xc44a4ab0821725e,0xc4aed50203ca316,0xc102e01be952d26,0xfad7269e0ae5dc8,0xaaf3e78213ecfc7,0x68324b26d3f4f23,0xfb415b62e6e7e56,0x480e50a9021dc2c,0x6ea8dd092f9e5b7,0x131fc55964ae59,0x6cc7fd95da60df1,0x622c55d7caafc3b,0x62ad9a3555c2417,0xfb241bb83a137f8,0xf50812532b8d3d3,0xb7821a7cbed38d1,0x2d1fca8253b4708,0x784738d18132d56,0xa6f5c5d495a4adc,0xd97efc165c84840,0x64ada76d555f876,0xd6bbeeeae656dd0,0x44d5715e75c3322,0x81020dfd361730,0xbe3c08ad068c325,0x53907385d1ebcb3,0xa4cd97e621025b4,0xd094efd0b4abb56,0x698269b759dae1,0xcd69fa5084b24fc,0x99fd2a4d03ee648,0x80955bb4da2b3df,0x51a9002eaf6d228,0xe5bb94cc2fbf7f3,0xa83a6bd9a9f857d,0xbad405bcdef4289,0x5d9c83142040811,0xb48282901b2655d,0xe2f856ebc616423,0xa5089208159bc96,0xb17c2dad6fa05a6,0xbb4ba40002907fc,0xf944d43de6179d5,0xf])]
set_option maxHeartbeats 0 in
private lemma s_27_0_9 : checkBatch 27 p_27_0_9 = true := batF_sound (by decide +kernel)
private def p_27_0_10 : List (Nat × Nat × List Nat) := [(4,194,[0xf6813dd37d43075,0xb939e2a10000005,0x26c455ba2622217,0x6b6ac2d961c34ac,0x284614d66cb6fc5,0x615588767f5a221,0x783ae0f8f65d389,0x77efceff1e84091,0xf76f5ffc9943014,0x7a14c3baabf0218,0x172661416,0x11b4fca65050000,0x400000000106dd3,0xa4f3f255e1d89a8,0xec684000000083,0xa7d6161baf834df,0xc2ce4d5f8ac90,0x40b82e840810000,0x61f39724e602065,0xb39add991585b85,0x8244e9a5ee2d3b5,0x224c39364d8c2bb,0x67f716d67acde34,0x7fc579621856ab7,0x68585d3edc8443a,0xaa35b5a456cead3,0xc4985508dd26397,0x3b233dc97a])]
set_option maxHeartbeats 0 in
private lemma s_27_0_10 : checkBatch 27 p_27_0_10 = true := batF_sound (by decide +kernel)
private def p_27_0_11 : List (Nat × Nat × List Nat) := [(4,193,[0xf849b0963501325,0x989782a10000005,0xdf12d5fca3b356d,0x32cac190694a06c,0xa848fad5048a8ac,0x8facc58181b4492,0xe0099dfae414204,0xf781219842a475d,0x6e6a7f1792fb541,0xe648408e4e7624,0xeb57258963e9d9b,0xaa5f6a78d4c1faf,0x50e3dd24b56c8e1,0x99621d67353ea77,0xde85fae61ca1023,0x9c8fa6ee15e7241,0xa432a53eb0be35a,0x62cd484583f72f4,0x6ce55ff456b,0x0,0x8000000000,0xc50ccdfdd340000,0x3981d8,0xe98c2a0b4a1d000,0xe861f420408e68e,0x6cf2b98333b6b8b,0xfe5b3cea4703254,0xab284ccbeb117d,0x2ae31cadbb23b7c,0x0,0xba965f2a1000000,0x7cd8855ba2609e6,0x3670ff448f,0xc9f9b70525dda84,0x89f5d94e38fd590,0xad0c9400000c5a3,0x8102202045e3f01,0xb90de6908102040,0xf2ff0ae4b10014e,0x8d55501022aae9b,0x2dab7495df5c137,0xb9c0c6e72fa7ece,0xab27bc1ed9883ed,0xb0304a428838dbb,0x1b8632383abc915,0xaed71680675cea0,0x88ac066fa5572d,0x11958360df2f3ad,0x27b28408105c44e,0x1f5c09e3ed89fba,0xda37f995591e35f,0x5b0304a42881a34,0x60609483c91f5b3,0x370c64830c52c2b,0xe0f8fd9322a8440,0xd443c1b5b9403f2,0x120ec508b26e23,0x54de5add2ce2524,0xda555da8c077747,0xf72a0dc6b4048f2,0x449810f3460f1a,0xe2c467a88c5a102,0xf6410194295da6e,0xb758ac932a0dba8,0x76a96e1])]
set_option maxHeartbeats 0 in
private lemma s_27_0_11 : checkBatch 27 p_27_0_11 = true := batF_sound (by decide +kernel)
private def p_27_0_12 : List (Nat × Nat × List Nat) := [(4,192,[0x2f9881f307b2a84,0xaf2840000000c21,0xa5aaefaf29abb5a,0x153e50b57e50798,0x272c90eca100000,0x99a166d6c90deed,0xdc7142557e58ea7,0xd42d97424171928,0xa851cc1e82330])]
set_option maxHeartbeats 0 in
private lemma s_27_0_12 : checkBatch 27 p_27_0_12 = true := batF_sound (by decide +kernel)
private def b_27_0 : List (Nat × Nat × List Nat) := p_27_0_0 ++ (p_27_0_1 ++ (p_27_0_2 ++ (p_27_0_3 ++ (p_27_0_4 ++ (p_27_0_5 ++ (p_27_0_6 ++ (p_27_0_7 ++ (p_27_0_8 ++ (p_27_0_9 ++ (p_27_0_10 ++ (p_27_0_11 ++ p_27_0_12)))))))))))
private lemma t_27_0 : checkBatch 27 b_27_0 = true := cb_app s_27_0_0 (cb_app s_27_0_1 (cb_app s_27_0_2 (cb_app s_27_0_3 (cb_app s_27_0_4 (cb_app s_27_0_5 (cb_app s_27_0_6 (cb_app s_27_0_7 (cb_app s_27_0_8 (cb_app s_27_0_9 (cb_app s_27_0_10 (cb_app s_27_0_11 s_27_0_12)))))))))))
private def k_27 : List (Nat × Nat) := [(4,240),(4,232),(4,228),(4,226),(4,225),(4,224),(4,216),(4,212),(4,210),(4,209),(4,208),(4,204),(4,202),(4,201),(4,200),(4,198),(4,197),(4,196),(4,195),(4,194),(4,193),(4,192)]
set_option maxHeartbeats 0 in
private lemma te_27 : checkCidEmpty 27 k_27 = true := by decide +kernel
private lemma cov_27 : CidCovered 27 := by
  refine cidCovered_of_forall 27 k_27 (fun p hp => ?_) te_27
  have hkeq : k_27 = (b_27_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_27_0 hp

private def p_36_0_0 : List (Nat × Nat × List Nat) := [(3,240,[0x2e6a00c85d9530f]),(3,232,[0x4]),(3,228,[0x4]),(3,226,[0x10204]),(3,225,[0x10204]),(3,216,[0x0]),(3,212,[0x0]),(3,210,[0x0]),(3,209,[0x0]),(3,204,[0x0]),(3,202,[0xc]),(3,201,[0xc])]
set_option maxHeartbeats 0 in
private lemma s_36_0_0 : checkBatch 36 p_36_0_0 = true := batF_sound (by decide +kernel)
private def p_36_0_1 : List (Nat × Nat × List Nat) := [(3,198,[0x210]),(3,197,[0x2e2a51d94c806af,0x1]),(3,195,[0x5128eca46207f8c,0x6008c5d9529f217,0x654b3c8040812ea,0xc8412fb89a01327,0x2ea611d58]),(4,240,[0xe4a583adcec2290,0x9bf207f849d0679,0xa8c183060c1939e,0x277d38e4e2c7e53,0x35b65b539665183,0x80833faa4064e67,0xa9148109e76fab3,0x7c33aa9b197eade,0x6181a12acc23472,0x2cc93a6ed6328ca,0x273d934d88e09d1,0x66d2cd49195f424,0xba7bde12ce1d51a,0x278]),(4,232,[0x408102040810204,0x40810204081020,0x4081020408102]),(4,228,[0x408102040810204,0x40810204081020,0x4081020408102]),(4,226,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x102040810204]),(4,225,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x102040810204]),(4,224,[0x408102040810204,0x40810204081020,0x204081020408102,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x810204081020]),(4,216,[0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_36_0_1 : checkBatch 36 p_36_0_1 = true := batF_sound (by decide +kernel)
private def p_36_0_2 : List (Nat × Nat × List Nat) := [(4,212,[0x0,0x0,0x0]),(4,210,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,209,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,208,[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,204,[0x855e08328c86a90,0x99a5b1cf423c679,0x137b,0x0,0x0]),(4,202,[0x183060c183060c,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,201,[0x183060c183060c,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,200,[0xc183060c183060c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,198,[0x420408102040810,0x10204081020,0x0,0x0,0x0,0x0,0x0,0x0]),(4,197,[0xf2a4471a719229d,0x9df7a735826a1ac,0xc45df8772e02567,0x22efc3b97012b3c,0x22b3fb6dbccd9e6,0x4651d8128bec1ee,0x5f4351a860677b5,0x71589251c338260,0x4081020481a135,0x102,0x0,0x0,0x0,0x0,0x0,0x0]),(4,196,[0xdee61b4391a7801,0x380961045204084,0xfc5355e8cef7ec4,0x87f46ad665cae67,0x9149d0303399ea4,0x1c3d9598f00e814,0x81021db7c9f4f1,0x40810204,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_36_0_2 : checkBatch 36 p_36_0_2 = true := batF_sound (by decide +kernel)
private def p_36_0_3 : List (Nat × Nat × List Nat) := [(4,195,[0xf7e27b9b023060c,0xb5b462a909e7527,0x610203279e9cb84,0xcc45f095058d794,0x622f84a82c6bcb3,0xfcc3224bb24759e,0x7660890183064f2,0x9756799d1ff058,0xbf1b383407db1c6,0x909a8a67304833,0x1a735fdb5f7de0b,0x102040810204081,0x810204081020408,0xca1020408102040,0x49d62bd0f7724bf,0x40810204081020,0x8102,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,194,[0x2030810203060c,0x10204080c183081,0x810204060c20408,0x20408102040810,0x102040810204081,0x810204081020408,0x81020408102100,0x408102040840204,0x40810204084060,0x204081021018102,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_36_0_3 : checkBatch 36 p_36_0_3 = true := batF_sound (by decide +kernel)
private def p_36_0_4 : List (Nat × Nat × List Nat) := [(4,193,[0xecc1b5b0aa3060c,0xa7f2410919e3677,0xa6a00378ce097c9,0x887013560688f4f,0xc460c193be0e573,0x33cd94a9286d6d4,0x9e3076c1d4b7c8e,0x4c90b062b542961,0x4e8f01d7e9c496c,0x12ae2c480ec1966,0xc90a05e8ca782ee,0x2ddca2a8268c61d,0x4f9bb721c66a297,0xa4b21fcaa34c604,0x96b4460c9e1d7d0,0x16e331f5cc25c77,0xe015c551f19fa92,0x6ab0ba80c880bcd,0x11bfcf16028dc64,0x810204081020408,0x81020408102040,0x408110040810204,0x40810204081020,0xb5845975865d342,0x460408102040932,0x382b5e4814cf519,0xa10204081020409,0x9e5ea09508b2406,0x6b605f45503060c,0x9d63a88cd627cb6,0x842bcb468b788c3,0x20451353f31134,0x102040810204081,0xb0308c081020408,0xa906649d07291d9,0x408c340bf97e5c9,0x1020,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0])]
set_option maxHeartbeats 0 in
private lemma s_36_0_4 : checkBatch 36 p_36_0_4 = true := batF_sound (by decide +kernel)
private def p_36_0_5 : List (Nat × Nat × List Nat) := [(4,192,[0xb771277937d460c,0x878a299fafb3485,0x810203061069931,0x7e889aa00b34240,0x37447998460c9b1,0xd482158332780b1,0x9de3c2176cd0f16,0xecc400c09c191fe,0xdae231834832dc3,0x2b5768a14ce0692,0x21f928ff24d8ae,0x102040810204081,0x810204081020408,0xea1020408102100,0x49aba118810b936,0x840810204081020,0x74f96106608205e,0xa619e20480c1832,0x58dec6b32ce9b17,0x3cb4193af7d74dd,0x81024df5c14497,0x408102040810204,0x102030204081020,0x28c081020408102,0x4ead1c9c0c13dbb,0x2412c63ee70ac4,0xf19eb113ba9a00b,0xd99420408102043,0x408bdc5f89e438c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]),(4,184,[0xc183060c183060c,0x3060]),(4,180,[0xdbf907f83968a90,0xed77aaf65204279,0x837ff18ecd644ef,0x9ca7bb047ec63a1,0xbd6a68aed9cda0b,0xce82909cade2789,0x514edf4cdc5b64,0x497a9100c426]),(4,178,[0xc18306102040810,0x10203060c184080,0x810204081020306,0x102040])]
set_option maxHeartbeats 0 in
private lemma s_36_0_5 : checkBatch 36 p_36_0_5 = true := batF_sound (by decide +kernel)
private def p_36_0_6 : List (Nat × Nat × List Nat) := [(4,177,[0xf3c94b062fe8e85,0x9e4a58317f4742c,0xcea59a893795567,0x96f8ac3e8d84307,0xc74306ecd09d9c1,0x65e27ec23060fd8,0x183060c9e6dbdf2,0xb789c346eda328c,0x217c21b5b6a3272,0x82e72940619ceef,0x3dfd6a3063b6736,0xd62e59e7a766ec2,0x82a0ce0da677691,0x1995a73e792e721,0x7c320627a4548a2,0x11a66de271a5bd,0x2c09cc8180285a9,0x4ce4004c8c5c66c,0x206429f59d8275d,0x449d5a2f8a6b8b,0xf184229a4c8ac14,0xc]),(4,176,[0xecf08f545044810,0xbbe00123a433832,0x1522906e1d1fb0d,0x60c183060d1f3b,0x293878a3060c203,0xc783d19b5d5b9ef,0xea3060d0c7726e6,0xc3b4195826f2514,0x6d3daddeb87628,0x7a58c10a6dca427,0xa27a54548103b7c,0x8dcf22765ebd29,0xcf1b9519ed0ad68,0xe30fa9f96c712be,0xeaa41bfa728d209,0x6dd593a94eb6f]),(4,172,[0x408102040810204,0x1020]),(4,170,[0x408102040810204,0x40810204081020,0x204081020408102,0x40810]),(4,169,[0x408102040810204,0x40810204081020,0x204081020408102,0x40810]),(4,168,[0x408102040810204,0x40810204081020,0x204081020408102,0x8102040810]),(4,166,[0x408102102040810,0x40810204081020,0x204081020408102,0x40810])]
set_option maxHeartbeats 0 in
private lemma s_36_0_6 : checkBatch 36 p_36_0_6 = true := batF_sound (by decide +kernel)
private def p_36_0_7 : List (Nat × Nat × List Nat) := [(4,165,[0x4f0d08ff90dc0cc,0xc17c06e43d25679,0x20408102204107e,0x20408102040810,0x102040810204081,0x408]),(4,164,[0x5c764dfb1a54810,0x9fe7879fdfb382b,0xe5efbd8db11facd,0x204081020cf6b2,0x102040810204081,0x810204081020408,0x8102040]),(4,163,[0xb95c902ef395a90,0xc183060c183279,0x78cfc0481018306,0xc67e033ce895426,0x950909e744aa133,0x5c671a863356218,0xaaee156b4fae939,0x9c15b44d152d18,0x639360437750769,0xc86a14ee06c2322,0x20408102049e53,0x102040810204081,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x102]),(4,162,[0xc183060c1830810,0x10204060c183060,0x810204081020408,0x610204080c1840,0x102040810204204,0x810204081020408,0x81020408102040,0x408102040810204,0x40810204081020,0x81020408102])]
set_option maxHeartbeats 0 in
private lemma s_36_0_7 : checkBatch 36 p_36_0_7 = true := batF_sound (by decide +kernel)
private def p_36_0_8 : List (Nat × Nat × List Nat) := [(4,161,[0xcb92ff761fae8c1,0xecb10f6164b600c,0x60c183060c18307,0xa6c4890460c1830,0x9ee9e8b38c96dc3,0x3bfb519ac54bd39,0x5e56ab4e732d256,0x1d9366b1639e1aa,0x95e2e0d98f23de0,0xda17709bfcda9db,0x68ce322404cba1b,0x4699e0e205394d,0xb362fd338a9e49e,0x69079a5d1d1a053,0x483cd2ecd6a0eed,0x7b58e9f7a94c68b,0xc890132e86f6846,0x1475dd6c28c1938,0xc82b148c675358a,0x2788280ad39ccb4,0xc93c0ac77088f3f,0x87f066c5fa67153,0xc18d30227675f0,0xd8fb4f14072a306,0xf37066ce6ac9bfe,0x47dbf7ac5a5cbed,0xcfed6262ce6f772,0x1f970ac768779c6,0x235d5d8293eb27d,0x5119399ac24b369,0x6cc9321df9eabed,0x59f1e20aefa8ca,0x102040810204081,0x810204081020408,0x81020408102040,0x8102040810204])]
set_option maxHeartbeats 0 in
private lemma s_36_0_8 : checkBatch 36 p_36_0_8 = true := batF_sound (by decide +kernel)
private def p_36_0_9 : List (Nat × Nat × List Nat) := [(4,160,[0xb034d51ea8da085,0xc183060c183064,0xd244a4081020306,0xc0859cac362e008,0x880cdded7f440d7,0x8462510b8bbcbd6,0xb121bf0cb692e2,0x5962d763cff5659,0x4746f2f047c1854,0x586c5c011a48948,0x6d3f98cdb120b39,0xe0795183060c5c3,0x95484da91e81be3,0x231f6d3eac4e45b,0x198efb6080153ed,0xd0c1c33722658e,0xf69f69acafc848,0x2a90204060c2027,0x3258be85662da20,0x892c826ac080518,0xac77e8de9208c7b,0x3e9c79d8b7c45f0,0xee796c0051833b0,0x204081021c660d6,0x20408102040810,0x102040810204081,0x20408]),(4,156,[0xe350cbe55a874b1,0xf52f00de13e8484,0x4b2a810e976ad39,0x24bd]),(4,154,[0xc183060c183060c,0x60]),(4,153,[0xc183060c183060c,0x60]),(4,152,[0xc183060c183060c,0x3060]),(4,150,[0x20408102040810,0x81]),(4,149,[0xf3bec07432f0a25,0x1b78837b35bf46c,0xfa662cfe7561967,0x7e74815569f9a76,0xc1d8c4cb6881804,0x32853ba0740b4e6,0x29a40e048604e6,0xe0f9af728a3e5c9,0x33a123105805052,0xf350a8609f9ac7c,0x7cb9204])]
set_option maxHeartbeats 0 in
private lemma s_36_0_9 : checkBatch 36 p_36_0_9 = true := batF_sound (by decide +kernel)
private def p_36_0_10 : List (Nat × Nat × List Nat) := [(4,148,[0xe31e1647b69e041,0xccb4e1b8591c484,0x34e4b0189020d39,0x19c5e035a606e3a,0x8367c2d222a1cb,0xc680b117c2e2b6f,0xc84484c787f4083,0xe39ce48500a7]),(4,147,[0xdf603a197851290,0xbc41bd9b1c2f679,0xa2c4dbb80d2138d,0x808c183064023f3,0x3264fae5ab3c707,0x97c4c673c199518,0x55d8d94e18484da,0x5ec6f959c302c9d,0x3d203060c1f2e47,0xcd604d3f396480,0x68bbb28fa95bc6,0xdb426c965d654a4,0xa0a6716695b4538,0x5a]),(4,146,[0xc18308102040810,0xc1830810203060,0x810204080c20406,0x2040]),(4,145,[0xe31d64a4fa6f3f1,0xdf3a579ed7e67ac,0xea1ce563a62db4e,0xf9c8233f35602fd,0x84f4423bc92569c,0x447760d4426bfe5,0xa98788c1831a448,0xc76a66ec4d2bb07,0xc18ee12e3a4823,0xbba0692c3518306,0xe0eb645463feaf0,0x415eb02764f2057,0xb2ba8c19e0fc987,0xf996012a6917235,0xcab023c01e1376c,0x2538e5613f0dac3,0xec0724a42b73370,0x59790a85d3d1515,0x71a6810449f3fd9,0x3f400e33151764a,0x9])]
set_option maxHeartbeats 0 in
private lemma s_36_0_10 : checkBatch 36 p_36_0_10 = true := batF_sound (by decide +kernel)
private def p_36_0_11 : List (Nat × Nat × List Nat) := [(4,144,[0x66bb644eae14810,0x3f4b119982336a3,0x4f53c56511890df,0x42ac66b888f0a27,0x3060c18326c33d9,0x1e91e44a3061018,0xbe9b451611ec01f,0xf595460f0e7d886,0x71428065b69c005,0x8901f6379189216,0x7878d97bce44b7,0x235fffeab61b624,0x9bdce29a040851f,0x2f7]),(4,142,[0x40810]),(4,141,[0x64a77ce1fb8ee5,0xf2e96c74b87ee2a,0xa8299bc5b72fd5f,0x16]),(4,140,[0xd7ca283c6892355,0x244c1254e26c481,0x1123]),(4,139,[0x60c183060c]),(4,138,[0x3060c1830810]),(4,137,[0xb82195e2a385ad1,0xaf47eb0915fe24b,0x69080f6cdc4ad1d,0x3c9d684ab45404e,0x3063feac]),(4,136,[0xd16f3c16b44c2a1,0x1c6ee132ea49480,0x1d4dbef3b520dfd,0x6201e35]),(4,135,[0xad70d2e8a547105,0x1]),(4,134,[0x10]),(4,133,[0xb05691fa4a6a9f1,0x3]),(4,132,[0xd7894c4b0ad83d5,0x1])]
set_option maxHeartbeats 0 in
private lemma s_36_0_11 : checkBatch 36 p_36_0_11 = true := batF_sound (by decide +kernel)
private def b_36_0 : List (Nat × Nat × List Nat) := p_36_0_0 ++ (p_36_0_1 ++ (p_36_0_2 ++ (p_36_0_3 ++ (p_36_0_4 ++ (p_36_0_5 ++ (p_36_0_6 ++ (p_36_0_7 ++ (p_36_0_8 ++ (p_36_0_9 ++ (p_36_0_10 ++ p_36_0_11))))))))))
private lemma t_36_0 : checkBatch 36 b_36_0 = true := cb_app s_36_0_0 (cb_app s_36_0_1 (cb_app s_36_0_2 (cb_app s_36_0_3 (cb_app s_36_0_4 (cb_app s_36_0_5 (cb_app s_36_0_6 (cb_app s_36_0_7 (cb_app s_36_0_8 (cb_app s_36_0_9 (cb_app s_36_0_10 s_36_0_11))))))))))
private def k_36 : List (Nat × Nat) := [(3,240),(3,232),(3,228),(3,226),(3,225),(3,216),(3,212),(3,210),(3,209),(3,204),(3,202),(3,201),(3,198),(3,197),(3,195),(4,240),(4,232),(4,228),(4,226),(4,225),(4,224),(4,216),(4,212),(4,210),(4,209),(4,208),(4,204),(4,202),(4,201),(4,200),(4,198),(4,197),(4,196),(4,195),(4,194),(4,193),(4,192),(4,184),(4,180),(4,178),(4,177),(4,176),(4,172),(4,170),(4,169),(4,168),(4,166),(4,165),(4,164),(4,163),(4,162),(4,161),(4,160),(4,156),(4,154),(4,153),(4,152),(4,150),(4,149),(4,148),(4,147),(4,146),(4,145),(4,144),(4,142),(4,141),(4,140),(4,139),(4,138),(4,137),(4,136),(4,135),(4,134),(4,133),(4,132)]
set_option maxHeartbeats 0 in
private lemma te_36 : checkCidEmpty 36 k_36 = true := by decide +kernel
private lemma cov_36 : CidCovered 36 := by
  refine cidCovered_of_forall 36 k_36 (fun p hp => ?_) te_36
  have hkeq : k_36 = (b_36_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_36_0 hp

private def p_43_0_0 : List (Nat × Nat × List Nat) := [(3,449,[0x19e3b4de3494208,0x77457]),(3,401,[0x10204]),(3,393,[0x20408]),(3,389,[0xa9256c8531eb284,0xd5327d084a289e9,0x491b3]),(3,387,[0xf3de1ca50810208,0x11440813d3524e3,0x5470f1ca723bf05,0x48de4250a50500d,0xbb0e696bb89a542,0x13dc]),(3,385,[0xff3227f554f4404,0xdee83]),(3,337,[0x0]),(3,329,[0x0]),(3,325,[0x0]),(3,323,[0x0,0x0]),(3,321,[0x0]),(3,281,[0x8])]
set_option maxHeartbeats 0 in
private lemma s_43_0_0 : checkBatch 43 p_43_0_0 = true := batF_sound (by decide +kernel)
private def p_43_0_1 : List (Nat × Nat × List Nat) := [(3,277,[0x4]),(3,275,[0x810204,0x0]),(3,273,[0x4]),(3,269,[0x7cac79520211265,0x1814]),(3,267,[0x204081020408,0x0]),(3,265,[0x408]),(3,263,[0x5d2d03fdba79284,0x3dfbec2c0228a3e,0xadb94663aa9434c,0x84878284a2a4a3,0xca1020a42995ce3,0x28f974e078440df,0x38]),(3,261,[0x34f54f9b849169d,0xa93dca12dbe840f,0x284567]),(3,259,[0xfd29a60e89b4404,0xcd31b1aa74f7119,0xe840820a459ccf,0x284567a1db08a65,0xbe3c08e6350eb44,0x1675])]
set_option maxHeartbeats 0 in
private lemma s_43_0_1 : checkBatch 43 p_43_0_1 = true := batF_sound (by decide +kernel)
private def b_43_0 : List (Nat × Nat × List Nat) := p_43_0_0 ++ p_43_0_1
private lemma t_43_0 : checkBatch 43 b_43_0 = true := cb_app s_43_0_0 s_43_0_1
private def k_43 : List (Nat × Nat) := [(3,449),(3,401),(3,393),(3,389),(3,387),(3,385),(3,337),(3,329),(3,325),(3,323),(3,321),(3,281),(3,277),(3,275),(3,273),(3,269),(3,267),(3,265),(3,263),(3,261),(3,259)]
set_option maxHeartbeats 0 in
private lemma te_43 : checkCidEmpty 43 k_43 = true := by decide +kernel
private lemma cov_43 : CidCovered 43 := by
  refine cidCovered_of_forall 43 k_43 (fun p hp => ?_) te_43
  have hkeq : k_43 = (b_43_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_43_0 hp

private def b_45_0 : List (Nat × Nat × List Nat) := [(3,284,[0x10]),(3,282,[0x14]),(3,281,[0x7d4e3b76c5883d,0x48]),(3,280,[0xf4ec85b8f3940f9,0x1d]),(3,278,[0x3060c]),(3,277,[0x30610]),(3,276,[0xc]),(3,275,[0x26a59d49a1a6694,0x222408]),(3,274,[0x14]),(3,273,[0x61aa3e7255d24b9,0x2c])]
set_option maxHeartbeats 0 in
private lemma t_45_0 : checkBatch 45 b_45_0 = true := batF_sound (by decide +kernel)
private def k_45 : List (Nat × Nat) := [(3,284),(3,282),(3,281),(3,280),(3,278),(3,277),(3,276),(3,275),(3,274),(3,273)]
set_option maxHeartbeats 0 in
private lemma te_45 : checkCidEmpty 45 k_45 = true := by decide +kernel
private lemma cov_45 : CidCovered 45 := by
  refine cidCovered_of_forall 45 k_45 (fun p hp => ?_) te_45
  have hkeq : k_45 = (b_45_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_45_0 hp

private def p_49_0_0 : List (Nat × Nat × List Nat) := [(3,408,[0x8]),(3,404,[0x4]),(3,402,[0x10204]),(3,401,[0x10204]),(3,400,[0x204]),(3,396,[0x26dddd728005875,0x18]),(3,394,[0x20408]),(3,393,[0x20408]),(3,392,[0x408]),(3,390,[0x90224]),(3,389,[0x2fa609f3b6fad25,0x61b6ecd317d5098,0x4f3f]),(3,388,[0x1a88ab15d8c4295,0xdcb6d7b1e7b18b8,0x1c9])]
set_option maxHeartbeats 0 in
private lemma s_49_0_0 : checkBatch 49 p_49_0_0 = true := batF_sound (by decide +kernel)
private def p_49_0_1 : List (Nat × Nat × List Nat) := [(3,387,[0x7be1f821f2a3ad5,0x452840810408118,0xa4c431044ee7217,0x447392713eeb62a,0x8]),(3,386,[0x912040820424]),(3,385,[0xdcc6d9726c34635,0x386426a10208117,0x30c7167707199ce,0xc3befcabc4]),(3,384,[0x230b4d698b14208,0x4efa5]),(3,284,[0x24]),(3,282,[0x20408]),(3,281,[0x20408]),(3,280,[0x408]),(3,278,[0x10204]),(3,277,[0x10204]),(3,276,[0x204]),(3,275,[0x408102040810204,0x20])]
set_option maxHeartbeats 0 in
private lemma s_49_0_1 : checkBatch 49 p_49_0_1 = true := batF_sound (by decide +kernel)
private def p_49_0_2 : List (Nat × Nat × List Nat) := [(3,274,[0x102040810204]),(3,273,[0x102040810204]),(3,272,[0x10204]),(3,270,[0x91234]),(3,269,[0x91234]),(3,268,[0x1234]),(3,267,[0x810204081020408,0x40]),(3,266,[0x204081020408]),(3,265,[0x204081020408]),(3,264,[0x20408]),(3,263,[0xae1166a072b64e5,0x9123870e0204098,0x48]),(3,262,[0x6d2a565f80c3895,0xe6afe1a1ca84098,0xab67a9955c36989,0x2448e70c70e])]
set_option maxHeartbeats 0 in
private lemma s_49_0_2 : checkBatch 49 p_49_0_2 = true := batF_sound (by decide +kernel)
private def p_49_0_3 : List (Nat × Nat × List Nat) := [(3,261,[0xac2b586228e3135,0x112333989a84098,0x5de1e0625c38129,0x2448e6d6e2b]),(3,260,[0xd69e04dec4e0284,0x24208]),(3,259,[0x9f7f960a7d8af35,0x102040810408118,0xb6116e05ee28408,0x3362c1f4b5c50cc,0x704a8fa0b8a3554,0x44081021cdbac81,0x28665b152149245,0x5c5cdce15b70aae,0x8347cef9c4f3594,0x97042de9204af3c,0xb09777cc6d4706e,0x91224fd89]),(3,258,[0x88af8850810208,0x46a8810f3c3e438,0x15209dad368248b,0xae578b58a13e386,0xcaf16b1427c70c2,0x1]),(3,257,[0xae8707850810208,0xa5a881128839be6,0x7579d71793bf80f,0xb01de4371c5d073,0x6a3631b72e578e4,0x1])]
set_option maxHeartbeats 0 in
private lemma s_49_0_3 : checkBatch 49 p_49_0_3 = true := batF_sound (by decide +kernel)
private def b_49_0 : List (Nat × Nat × List Nat) := p_49_0_0 ++ (p_49_0_1 ++ (p_49_0_2 ++ p_49_0_3))
private lemma t_49_0 : checkBatch 49 b_49_0 = true := cb_app s_49_0_0 (cb_app s_49_0_1 (cb_app s_49_0_2 s_49_0_3))
private def k_49 : List (Nat × Nat) := [(3,408),(3,404),(3,402),(3,401),(3,400),(3,396),(3,394),(3,393),(3,392),(3,390),(3,389),(3,388),(3,387),(3,386),(3,385),(3,384),(3,284),(3,282),(3,281),(3,280),(3,278),(3,277),(3,276),(3,275),(3,274),(3,273),(3,272),(3,270),(3,269),(3,268),(3,267),(3,266),(3,265),(3,264),(3,263),(3,262),(3,261),(3,260),(3,259),(3,258),(3,257)]
set_option maxHeartbeats 0 in
private lemma te_49 : checkCidEmpty 49 k_49 = true := by decide +kernel
private lemma cov_49 : CidCovered 49 := by
  refine cidCovered_of_forall 49 k_49 (fun p hp => ?_) te_49
  have hkeq : k_49 = (b_49_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_49_0 hp

private def k_52 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
private lemma te_52 : checkCidEmpty 52 k_52 = true := by decide +kernel
private lemma cov_52 : CidCovered 52 :=
  cidCovered_of_forall 52 k_52 (fun _ h => nomatch h) te_52

private def k_53 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
private lemma te_53 : checkCidEmpty 53 k_53 = true := by decide +kernel
private lemma cov_53 : CidCovered 53 :=
  cidCovered_of_forall 53 k_53 (fun _ h => nomatch h) te_53

private def k_54 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
private lemma te_54 : checkCidEmpty 54 k_54 = true := by decide +kernel
private lemma cov_54 : CidCovered 54 :=
  cidCovered_of_forall 54 k_54 (fun _ h => nomatch h) te_54

private def k_65 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
private lemma te_65 : checkCidEmpty 65 k_65 = true := by decide +kernel
private lemma cov_65 : CidCovered 65 :=
  cidCovered_of_forall 65 k_65 (fun _ h => nomatch h) te_65

private def b_70_0 : List (Nat × Nat × List Nat) := [(2,774,[0x10]),(2,773,[0x3]),(2,772,[0x4ade2a43ad620f9,0x2e]),(2,771,[0x3]),(2,770,[0x10]),(2,769,[0x278f2cf698de215,0x6b]),(2,768,[0x3])]
set_option maxHeartbeats 0 in
private lemma t_70_0 : checkBatch 70 b_70_0 = true := batF_sound (by decide +kernel)
private def k_70 : List (Nat × Nat) := [(2,774),(2,773),(2,772),(2,771),(2,770),(2,769),(2,768)]
set_option maxHeartbeats 0 in
private lemma te_70 : checkCidEmpty 70 k_70 = true := by decide +kernel
private lemma cov_70 : CidCovered 70 := by
  refine cidCovered_of_forall 70 k_70 (fun p hp => ?_) te_70
  have hkeq : k_70 = (b_70_0.map fun t => (t.1, t.2.1)) := by decide +kernel
  rw [hkeq] at hp
  exact mem_batch_exists t_70_0 hp

private def k_76 : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
private lemma te_76 : checkCidEmpty 76 k_76 = true := by decide +kernel
private lemma cov_76 : CidCovered 76 :=
  cidCovered_of_forall 76 k_76 (fun _ h => nomatch h) te_76

end E19H3VAL_H1_3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro cid hcid
  simp only [sub3, List.mem_cons, List.not_mem_nil, or_false] at hcid
  rcases hcid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19H3VAL_H1_3.cov_15
  · exact E19H3VAL_H1_3.cov_27
  · exact E19H3VAL_H1_3.cov_36
  · exact E19H3VAL_H1_3.cov_43
  · exact E19H3VAL_H1_3.cov_45
  · exact E19H3VAL_H1_3.cov_49
  · exact E19H3VAL_H1_3.cov_52
  · exact E19H3VAL_H1_3.cov_53
  · exact E19H3VAL_H1_3.cov_54
  · exact E19H3VAL_H1_3.cov_65
  · exact E19H3VAL_H1_3.cov_70
  · exact E19H3VAL_H1_3.cov_76
