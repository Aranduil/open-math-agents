import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-! Proof that no chordless six-cycle or seven-cycle exists in S_5 when max pair degree is at most eight. -/

open private QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi cblk csz balScore nb S5 e5 phi2 IsChordlessCycle
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

namespace E19H4Absorb7Pd8
open Finset E19QuadTight
open scoped Classical

lemma w_deg_in_cycle_indep {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {m : ℕ} {f : Fin m → V} (hC : IsChordlessCycle M A m f)
    {w : V} {j k : Fin m}
    (hwj : ({w, f j} : B) ∈ remaining M A) (hwk : ({w, f k} : B) ∈ remaining M A)
    (hjk : ({f j, f k} : B) ∈ remaining M A) : rdeg M A w ≤ 3 := by
  have hFj : (univ : Finset I) \ used c A (f j) ⊆ used c A w := by
    intro i hi
    have hna := no_add hA hmin hwj
    have him : i ∈ used c A w ∪ used c A (f j) := hna ▸ mem_univ i
    exact (mem_union.mp him).resolve_right (mem_sdiff.mp hi).2
  have hFk : (univ : Finset I) \ used c A (f k) ⊆ used c A w := by
    intro i hi
    have hna := no_add hA hmin hwk
    have him : i ∈ used c A w ∪ used c A (f k) := hna ▸ mem_univ i
    exact (mem_union.mp him).resolve_right (mem_sdiff.mp hi).2
  have hdisj := free_disj_of_rem hA hmin hjk
  have hc1 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 j)
  have hc2 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 k)
  have huw : 6 ≤ (used c A w).card := by
    have h1 := card_le_card (union_subset hFj hFk)
    rw [card_union_of_disjoint hdisj] at h1
    omega
  have h9 := rdeg_add_used_le_nine hM hd hc hA w
  omega

lemma no_c7 {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {f : Fin 7 → V} (hC : IsChordlessCycle M A 7 f) : False := by
  let C := (univ : Finset (Fin 7)).image f
  let W := (univ : B) \ C
  have hsum := cycle_out_edges_eq hC
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hcardC : C.card = 7 := by rw [card_image_of_injective _ hC.2.1, card_univ, Fintype.card_fin]
  have hcardW : W.card = 5 := by
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h
    omega
  have hle3 : ∀ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 3 := by
    intro w _
    by_contra! hgt
    let T := (univ : Finset (Fin 7)).filter fun k => ({w, f k} : B) ∈ remaining M A
    have hTcard : T.card = (nb (remaining M A) w ∩ C).card := by
      refine card_bij (fun k _ => f k) ?_ ?_ ?_
      · intro k hk; exact mem_inter.mpr ⟨mem_nb.mpr (mem_filter.mp hk).2, mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩
      · intro j _ k _ h; exact hC.2.1 h
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx2
        exact ⟨k, mem_filter.mpr ⟨mem_univ _, mem_nb.mp hx1⟩, rfl⟩
    have h4 : 4 ≤ T.card := by omega
    have h_edge : ∀ S : Finset (Fin 7), 4 ≤ S.card → ∃ j ∈ S, ∃ k ∈ S, (j.val + 1) % 7 = k.val := by
      intro S hS
      by_contra! hno
      have h01 : (S ∩ ({0, 1} : Finset (Fin 7))).card ≤ 1 := by
        by_contra! h2
        have hsub : ({0, 1} : Finset (Fin 7)) ⊆ S := by
          have hp : ({0, 1} : Finset (Fin 7)).card = 2 := card_pair (by decide)
          have heq := eq_of_subset_of_card_le (s := S ∩ ({0, 1} : Finset (Fin 7))) (t := ({0, 1} : Finset (Fin 7))) inter_subset_right (by omega)
          exact heq ▸ inter_subset_left
        exact hno 0 (hsub (by simp)) 1 (hsub (by simp)) rfl
      have h23 : (S ∩ ({2, 3} : Finset (Fin 7))).card ≤ 1 := by
        by_contra! h2
        have hsub : ({2, 3} : Finset (Fin 7)) ⊆ S := by
          have hp : ({2, 3} : Finset (Fin 7)).card = 2 := card_pair (by decide)
          have heq := eq_of_subset_of_card_le (s := S ∩ ({2, 3} : Finset (Fin 7))) (t := ({2, 3} : Finset (Fin 7))) inter_subset_right (by omega)
          exact heq ▸ inter_subset_left
        exact hno 2 (hsub (by simp)) 3 (hsub (by simp)) rfl
      have h45 : (S ∩ ({4, 5} : Finset (Fin 7))).card ≤ 1 := by
        by_contra! h2
        have hsub : ({4, 5} : Finset (Fin 7)) ⊆ S := by
          have hp : ({4, 5} : Finset (Fin 7)).card = 2 := card_pair (by decide)
          have heq := eq_of_subset_of_card_le (s := S ∩ ({4, 5} : Finset (Fin 7))) (t := ({4, 5} : Finset (Fin 7))) inter_subset_right (by omega)
          exact heq ▸ inter_subset_left
        exact hno 4 (hsub (by simp)) 5 (hsub (by simp)) rfl
      have h6 : (S ∩ ({6} : Finset (Fin 7))).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      have hun : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5}) ∪ (S ∩ {6}) := by
        ext x; fin_cases x <;> simp
      have hsum : S.card ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card + (S ∩ {6}).card := by
        conv_lhs => rw [hun]
        have a := card_union_le ((S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5})) (S ∩ {6})
        have b := card_union_le ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})) (S ∩ {4, 5})
        have c := card_union_le (S ∩ {0, 1}) (S ∩ {2, 3})
        omega
      -- So all 4 intersections have card 1, hence 6 ∈ S, 0 ∉ S => 1 ∈ S => 2 ∉ S => 3 ∈ S => 4 ∉ S => 5 ∈ S => (5,6) edge!
      have h6in : (6 : Fin 7) ∈ S := by
        by_contra h6n
        have h6z : (S ∩ ({6} : Finset (Fin 7))).card = 0 := by simp [Finset.inter_singleton_of_notMem h6n]
        omega
      have h0n : (0 : Fin 7) ∉ S := fun h0 => hno 6 h6in 0 h0 rfl
      have h1in : (1 : Fin 7) ∈ S := by
        by_contra h1n
        have hz : (S ∩ ({0, 1} : Finset (Fin 7))).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
          rcases (show x = 0 ∨ x = 1 by simpa using (mem_inter.mp hx).2) with rfl | rfl
          · exact h0n (mem_inter.mp hx).1
          · exact h1n (mem_inter.mp hx).1
        omega
      have h2n : (2 : Fin 7) ∉ S := fun h2 => hno 1 h1in 2 h2 rfl
      have h3in : (3 : Fin 7) ∈ S := by
        by_contra h3n
        have hz : (S ∩ ({2, 3} : Finset (Fin 7))).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
          rcases (show x = 2 ∨ x = 3 by simpa using (mem_inter.mp hx).2) with rfl | rfl
          · exact h2n (mem_inter.mp hx).1
          · exact h3n (mem_inter.mp hx).1
        omega
      have h4n : (4 : Fin 7) ∉ S := fun h4 => hno 3 h3in 4 h4 rfl
      have h5in : (5 : Fin 7) ∈ S := by
        by_contra h5n
        have hz : (S ∩ ({4, 5} : Finset (Fin 7))).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
          rcases (show x = 4 ∨ x = 5 by simpa using (mem_inter.mp hx).2) with rfl | rfl
          · exact h4n (mem_inter.mp hx).1
          · exact h5n (mem_inter.mp hx).1
        omega
      exact hno 5 h5in 6 h6in rfl
    obtain ⟨j, hj, k, hk, hjk⟩ := h_edge T h4
    have hr3 := w_deg_in_cycle_indep hM hd hc hA hmin hC (mem_filter.mp hj).2 (mem_filter.mp hk).2
      ((hC.2.2.2 j k).mpr (Or.inl hjk))
    have hdeg_ge : 4 ≤ rdeg M A w := by
      have h1 : (nb (remaining M A) w ∩ C).card ≤ (nb (remaining M A) w).card := card_le_card inter_subset_left
      rw [nb_card hrem2] at h1
      change (nb (remaining M A) w ∩ C).card ≤ rdeg M A w at h1
      omega
    omega
  have hle : ∑ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 3 * W.card := by
    calc _ ≤ ∑ _w ∈ W, 3 := sum_le_sum hle3
      _ = 3 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 3 * 7 at hsum
  omega

-- Decidable finite check for C_6 impossibility!
private def popc7 (x : Nat) : Nat :=
  let a := (x &&& 0x55) + ((x >>> 1) &&& 0x55)
  let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b &&& 0x0f) + (b >>> 4)

private def c6ChkOff (us : Array Nat) (k fk c : Nat) (tp tm : Bool) (off : Nat) : Bool :=
  let z := (k + off) % 6
  let uz := us[z]!
  if (uz &&& (1 <<< c)) == 0 then false
  else if (fk &&& uz) != fk then false
  else if tp && off == 2 then false
  else if tm && off == 4 then false
  else
    let y1 := (z + 5) % 6
    let y2 := (z + 1) % 6
    let ok1 := if tp then
        (y1 == (k + 1) % 6 || (us[y1]! &&& (1 <<< c)) != 0) &&
        (y2 == (k + 1) % 6 || (us[y2]! &&& (1 <<< c)) != 0)
      else true
    let ok2 := if tm then
        (y1 == (k + 5) % 6 || (us[y1]! &&& (1 <<< c)) != 0) &&
        (y2 == (k + 5) % 6 || (us[y2]! &&& (1 <<< c)) != 0)
      else true
    ok1 && ok2

private def c6GoodC (us : Array Nat) (k c : Nat) : Bool :=
  let uk := us[k]!
  if (uk &&& (1 <<< c)) == 0 then false
  else
    let fp := 127 - us[(k + 1) % 6]!
    let fm := 127 - us[(k + 5) % 6]!
    let fk := 127 - uk
    let tp := (fp &&& (1 <<< c)) != 0
    let tm := (fm &&& (1 <<< c)) != 0
    if !tp && !tm then true
    else c6ChkOff us k fk c tp tm 2 || c6ChkOff us k fk c tp tm 3 || c6ChkOff us k fk c tp tm 4

private def c6CntC (us : Array Nat) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | c + 1, acc => c6CntC us k c (if c6GoodC us k c then acc + 1 else acc)

private def c6OkK (us : Array Nat) (k : Nat) : Bool :=
  let need := 2 * popc7 (us[k]!) - 6
  if need == 0 then true else c6CntC us k 7 0 >= need

private def c6CheckTuple (u0 u1 u2 u3 u4 u5 : Nat) : Bool :=
  let us := #[u0, u1, u2, u3, u4, u5]
  c6OkK us 0 && c6OkK us 1 && c6OkK us 2 && c6OkK us 3 && c6OkK us 4 && c6OkK us 5

private def c6ValidU : List Nat :=
  (List.range 128).filter fun m => popc7 m == 3 || popc7 m == 4

private def c6NoSolution : Bool :=
  let vs := c6ValidU
  ([15, 7]).all fun u0 =>
    vs.all fun u1 =>
      if (u0 ||| u1) != 127 then true else
      vs.all fun u2 =>
        if (u1 ||| u2) != 127 then true else
        vs.all fun u3 =>
          if (u2 ||| u3) != 127 then true else
          vs.all fun u4 =>
            if (u3 ||| u4) != 127 then true else
            vs.all fun u5 =>
              if (u4 ||| u5) != 127 || (u5 ||| u0) != 127 then true
              else !c6CheckTuple u0 u1 u2 u3 u4 u5

private theorem c6NoSolution_true : c6NoSolution = true := by
  decide +kernel

private def mask7 (F : Finset I) : Nat :=
  ∑ i ∈ F, 2 ^ i.val

lemma mask7_lt (F : Finset I) : mask7 F ≤ 127 := by
  have h1 : mask7 F ≤ ∑ i : I, 2 ^ i.val := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h2 : ∑ i : I, 2 ^ i.val = 127 := by decide
  omega

lemma mask7_testBit (F : Finset I) (k : Nat) :
    (mask7 F).testBit k = decide (∃ i ∈ F, i.val = k) := by
  induction F using Finset.induction generalizing k with
  | empty => simp [mask7]
  | @insert a s ha ih =>
    have hs_lt : mask7 s < 128 := Nat.lt_succ_of_le (mask7_lt s)
    have hdisj : (mask7 s).testBit a.val = false := by
      rw [ih a.val, decide_eq_false_iff_not]
      rintro ⟨i, his, hi⟩
      exact ha (Fin.ext hi ▸ his)
    have hadd : mask7 (insert a s) = 2 ^ a.val + mask7 s := by
      unfold mask7; rw [sum_insert ha]
    rw [hadd]
    by_cases hk : k < 7
    · have hall : ∀ (a : Fin 7) (m : Fin 128) (k : Fin 7),
          m.val.testBit a.val = false →
          (2 ^ a.val + m.val).testBit k.val = (decide (a.val = k.val) || m.val.testBit k.val) := by
        decide +kernel
      have h1 := hall a ⟨mask7 s, hs_lt⟩ ⟨k, hk⟩ hdisj
      dsimp only at h1
      rw [h1, ih k]
      by_cases hak : a.val = k
      · subst hak; simp
      · simp [hak]
    · have hlt128 : 2 ^ a.val + mask7 s < 128 := by
        rw [← hadd]; exact Nat.lt_succ_of_le (mask7_lt _)
      have hfalse : (2 ^ a.val + mask7 s).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt128 (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 7 ≤ k)))
      rw [hfalse]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨i, _, hi⟩
      have := i.isLt; omega

lemma mask7_bit (F : Finset I) (i : I) :
    ((mask7 F &&& (1 <<< i.val)) != 0) = decide (i ∈ F) := by
  have hall : ∀ m : Fin 128, ∀ j : Fin 7, ((m.val &&& (1 <<< j.val)) != 0) = m.val.testBit j.val := by
    decide +kernel
  have h1 := hall ⟨mask7 F, Nat.lt_succ_of_le (mask7_lt F)⟩ i
  dsimp only at h1
  rw [h1, mask7_testBit]
  have hiff : (∃ j ∈ F, j.val = i.val) ↔ i ∈ F :=
    ⟨fun ⟨j, hj, hji⟩ => Fin.ext hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  simp [hiff]

lemma mask7_sdiff_univ (F : Finset I) :
    127 - mask7 F = mask7 ((univ : Finset I) \ F) := by
  have hdisj : Disjoint F ((univ : Finset I) \ F) := disjoint_sdiff
  have hun : F ∪ ((univ : Finset I) \ F) = univ := union_sdiff_of_subset (subset_univ F)
  have hsum : mask7 F + mask7 ((univ : Finset I) \ F) = 127 := by
    unfold mask7
    rw [← sum_union hdisj, hun]
    decide
  omega

lemma popc7_mask7 (F : Finset I) : popc7 (mask7 F) = F.card := by
  have hall : ∀ m : Fin 128, popc7 m.val = ∑ j : Fin 7, if m.val.testBit j.val then 1 else 0 := by
    decide +kernel
  have h1 := hall ⟨mask7 F, Nat.lt_succ_of_le (mask7_lt F)⟩
  dsimp only at h1
  rw [h1]
  calc ∑ j : Fin 7, (if (mask7 F).testBit j.val then 1 else 0)
      = ∑ j : Fin 7, (if j ∈ F then 1 else 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mask7_testBit]
        have hiff : (∃ i ∈ F, i.val = j.val) ↔ j ∈ F :=
          ⟨fun ⟨i, hi, hij⟩ => Fin.ext hij ▸ hi, fun hj => ⟨j, hj, rfl⟩⟩
        simp [hiff]
    _ = F.card := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]

lemma mask7_or_eq_127 (F G : Finset I) :
    (mask7 F ||| mask7 G == 127) = decide (F ∪ G = univ) := by
  have hbit : ∀ k, (mask7 F ||| mask7 G).testBit k = (mask7 (F ∪ G)).testBit k := by
    intro k
    rw [Nat.testBit_or, mask7_testBit, mask7_testBit, mask7_testBit]
    by_cases h : ∃ i ∈ F ∪ G, i.val = k
    · obtain ⟨i, hi, hik⟩ := h
      have hU : decide (∃ x ∈ F ∪ G, x.val = k) = true := decide_eq_true ⟨i, hi, hik⟩
      rw [hU]
      rcases mem_union.mp hi with hF | hG
      · have h1 : decide (∃ x ∈ F, x.val = k) = true := decide_eq_true ⟨i, hF, hik⟩
        rw [h1]; rfl
      · have h2 : decide (∃ x ∈ G, x.val = k) = true := decide_eq_true ⟨i, hG, hik⟩
        rw [h2]; simp
    · have hF : ¬ ∃ i ∈ F, i.val = k := fun ⟨i, hi, hik⟩ => h ⟨i, mem_union_left _ hi, hik⟩
      have hG : ¬ ∃ i ∈ G, i.val = k := fun ⟨i, hi, hik⟩ => h ⟨i, mem_union_right _ hi, hik⟩
      rw [decide_eq_false h, decide_eq_false hF, decide_eq_false hG]; rfl
  have hor : mask7 F ||| mask7 G = mask7 (F ∪ G) := Nat.eq_of_testBit_eq hbit
  rw [hor]
  by_cases hu : F ∪ G = univ
  · rw [hu]; decide
  · simp only [hu, decide_false, beq_eq_false_iff_ne]
    intro heq
    apply hu
    ext i
    simp only [mem_univ, iff_true]
    have ht := congrArg (fun n => n.testBit i.val) heq
    rw [mask7_testBit] at ht
    have h127 : (127 : Nat).testBit i.val = true := by
      have : ∀ j : Fin 7, (127 : Nat).testBit j.val = true := by decide
      exact this i
    rw [h127] at ht
    obtain ⟨j, hj, hji⟩ := of_decide_eq_true ht
    exact Fin.ext hji ▸ hj

lemma mask7_subset_iff (F G : Finset I) :
    ((mask7 F &&& mask7 G) == mask7 F) = decide (F ⊆ G) := by
  have hbit : ∀ k, (mask7 F &&& mask7 G).testBit k = (mask7 (F ∩ G)).testBit k := by
    intro k
    rw [Nat.testBit_and, mask7_testBit, mask7_testBit, mask7_testBit]
    by_cases hF : ∃ i ∈ F, i.val = k <;> by_cases hG : ∃ i ∈ G, i.val = k
    · obtain ⟨i1, hi1, h1⟩ := hF; obtain ⟨i2, hi2, h2⟩ := hG
      have heq : i1 = i2 := Fin.ext (h1.trans h2.symm)
      subst heq
      rw [decide_eq_true ⟨i1, hi1, h1⟩, decide_eq_true ⟨i1, hi2, h1⟩,
          decide_eq_true ⟨i1, mem_inter.mpr ⟨hi1, hi2⟩, h1⟩]; rfl
    · have hI : ¬ ∃ i ∈ F ∩ G, i.val = k := fun ⟨i, hi, hk⟩ => hG ⟨i, (mem_inter.mp hi).2, hk⟩
      rw [decide_eq_true hF, decide_eq_false hG, decide_eq_false hI]; rfl
    · have hI : ¬ ∃ i ∈ F ∩ G, i.val = k := fun ⟨i, hi, hk⟩ => hF ⟨i, (mem_inter.mp hi).1, hk⟩
      rw [decide_eq_false hF, decide_eq_true hG, decide_eq_false hI]; rfl
    · have hI : ¬ ∃ i ∈ F ∩ G, i.val = k := fun ⟨i, hi, hk⟩ => hF ⟨i, (mem_inter.mp hi).1, hk⟩
      rw [decide_eq_false hF, decide_eq_false hG, decide_eq_false hI]; rfl
  have hand : mask7 F &&& mask7 G = mask7 (F ∩ G) := Nat.eq_of_testBit_eq hbit
  rw [hand]
  by_cases hs : F ⊆ G
  · rw [inter_eq_left.mpr hs]; simp [hs]
  · simp only [hs, decide_false, beq_eq_false_iff_ne]
    intro heq
    apply hs
    intro i hi
    have ht := congrArg (fun n => n.testBit i.val) heq
    rw [mask7_testBit, mask7_testBit] at ht
    have h1 : decide (∃ j ∈ F, j.val = i.val) = true := decide_eq_true ⟨i, hi, rfl⟩
    rw [h1] at ht
    obtain ⟨j, hj, hji⟩ := of_decide_eq_true ht
    exact (mem_inter.mp (Fin.ext hji ▸ hj)).2

lemma exists_perm_u0 (F : Finset I) (h34 : F.card = 3 ∨ F.card = 4) :
    ∃ e : I ≃ I, mask7 (F.map e.toEmbedding) = if F.card = 4 then 15 else 7 := by
  let T : Finset I := if F.card = 4 then {0, 1, 2, 3} else {0, 1, 2}
  have hTcard : T.card = F.card := by
    rcases h34 with h | h <;> simp [T, h]
  have hCcard : ((univ : Finset I) \ F).card = ((univ : Finset I) \ T).card := by
    rw [card_sdiff_of_subset (subset_univ F), card_sdiff_of_subset (subset_univ T), hTcard]
  have e1 : {x : I // x ∈ F} ≃ {x : I // x ∈ T} :=
    Fintype.equivOfCardEq (by simp [hTcard])
  have e2 : {x : I // x ∉ F} ≃ {x : I // x ∉ T} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {x : I // x ∉ F} = ((univ : Finset I) \ F).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      have h2 : Fintype.card {x : I // x ∉ T} = ((univ : Finset I) \ T).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      omega)
  let e : I ≃ I :=
    { toFun := fun x => if hx : x ∈ F then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ T then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ F
        · simp only [hx, ↓reduceDIte, (e1 ⟨x, hx⟩).2]
          exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, hx⟩)
        · simp only [hx, ↓reduceDIte, (e2 ⟨x, hx⟩).2]
          exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, hx⟩)
      right_inv := fun y => by
        by_cases hy : y ∈ T
        · simp only [hy, ↓reduceDIte, (e1.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
        · simp only [hy, ↓reduceDIte, (e2.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, hy⟩) }
  refine ⟨e, ?_⟩
  have hmap : F.map e.toEmbedding = T := by
    ext y
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [e, Equiv.coe_fn_mk, hx, ↓reduceDIte, (e1 ⟨x, hx⟩).2]
    · intro hy
      refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
      simp only [e, Equiv.coe_fn_mk, (e1.symm ⟨y, hy⟩).2, ↓reduceDIte]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
  rw [hmap]
  rcases h34 with h | h
  · simp only [T, h, show (3 = 4) ↔ False by decide, ↓reduceIte]; decide
  · simp only [T, h, ↓reduceIte]; decide

private lemma fin6_has_edge : ∀ S : Finset (Fin 6), 4 ≤ S.card →
    ∃ j ∈ S, ∃ k ∈ S, (j.val + 1) % 6 = k.val := by decide

private lemma fin6_indep3_parity : ∀ S : Finset (Fin 6), S.card = 3 →
    (∀ j ∈ S, ∀ l ∈ S, (j.val + 1) % 6 ≠ l.val) →
    ∀ a : Fin 6, a ∉ S → (⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) ∈ S := by decide

set_option maxHeartbeats 800000 in
lemma no_c6 {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 8)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {f : Fin 6 → V} (hC : IsChordlessCycle M A 6 f) : False := by
  let C := (univ : Finset (Fin 6)).image f
  let W := (univ : B) \ C
  have hsum := cycle_out_edges_eq hC
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hcardC : C.card = 6 := by rw [card_image_of_injective _ hC.2.1, card_univ, Fintype.card_fin]
  have hcardW : W.card = 6 := by
    have h := card_sdiff_of_subset (subset_univ C)
    have h12 : (univ : B).card = 12 := by simp
    change W.card = _ at h
    omega
  have hle3 : ∀ w ∈ W, (nb (remaining M A) w ∩ C).card ≤ 3 := by
    intro w _
    by_contra! hgt
    let T := (univ : Finset (Fin 6)).filter fun k => ({w, f k} : B) ∈ remaining M A
    have hTcard : T.card = (nb (remaining M A) w ∩ C).card := by
      refine card_bij (fun k _ => f k) ?_ ?_ ?_
      · intro k hk; exact mem_inter.mpr ⟨mem_nb.mpr (mem_filter.mp hk).2, mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩
      · intro j _ k _ h; exact hC.2.1 h
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx2
        exact ⟨k, mem_filter.mpr ⟨mem_univ _, mem_nb.mp hx1⟩, rfl⟩
    have h4 : 4 ≤ T.card := by omega
    obtain ⟨j, hj, k, hk, hjk⟩ := fin6_has_edge T h4
    have hr3 := w_deg_in_cycle_indep hM hd hc hA hmin hC (mem_filter.mp hj).2 (mem_filter.mp hk).2
      ((hC.2.2.2 j k).mpr (Or.inl hjk))
    have hdeg_ge : 4 ≤ rdeg M A w := by
      have h1 : (nb (remaining M A) w ∩ C).card ≤ (nb (remaining M A) w).card := card_le_card inter_subset_left
      rw [nb_card hrem2] at h1
      change (nb (remaining M A) w ∩ C).card ≤ rdeg M A w at h1
      omega
    omega
  -- Every w in W has EXACTLY 3 R-neighbors in C!
  have heq3 : ∀ w ∈ W, (nb (remaining M A) w ∩ C).card = 3 := by
    intro w hw
    by_contra hne
    have hlt : (nb (remaining M A) w ∩ C).card ≤ 2 := by have := hle3 w hw; omega
    have hlt_sum : ∑ x ∈ W, (nb (remaining M A) x ∩ C).card < ∑ _x ∈ W, 3 :=
      sum_lt_sum hle3 ⟨w, hw, by omega⟩
    rw [sum_const, hcardW, smul_eq_mul] at hlt_sum
    change ∑ w ∈ W, (nb (remaining M A) w ∩ C).card = 3 * 6 at hsum
    omega
  -- Hence if w ∈ W has rdeg M A w ≥ 4, then N_R(w) ∩ C is {f 0, f 2, f 4} or {f 1, f 3, f 5}
  have hW_parity : ∀ w ∈ W, 4 ≤ rdeg M A w → ∀ k : Fin 6,
      ({w, f k} : B) ∉ remaining M A →
      ({w, f ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} : B) ∈ remaining M A := by
    intro w hw hr4 k hnk
    let T := (univ : Finset (Fin 6)).filter fun j => ({w, f j} : B) ∈ remaining M A
    have hTcard : T.card = 3 := by
      rw [← heq3 w hw]
      refine card_bij (fun j _ => f j) ?_ ?_ ?_
      · intro j hj; exact mem_inter.mpr ⟨mem_nb.mpr (mem_filter.mp hj).2, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
      · intro j _ l _ h; exact hC.2.1 h
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx2
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, mem_nb.mp hx1⟩, rfl⟩
    have hind : ∀ j ∈ T, ∀ l ∈ T, (j.val + 1) % 6 ≠ l.val := by
      intro j hj l hl hjl
      have hr3 := w_deg_in_cycle_indep hM hd hc hA hmin hC (mem_filter.mp hj).2 (mem_filter.mp hl).2
        ((hC.2.2.2 j l).mpr (Or.inl hjl))
      omega
    have hkT : k ∉ T := fun h => hnk (mem_filter.mp h).2
    exact (mem_filter.mp (fin6_indep3_parity T hTcard hind k hkT)).2
  -- Show each u_k has card 3 or 4
  have hu_card : ∀ k : Fin 6, (used c A (f k)).card = 3 ∨ (used c A (f k)).card = 4 := by
    intro k
    have hle4 : (used c A (f k)).card ≤ 4 := by
      have := rdeg_add_used_le_nine hM hd hc hA (f k); have := hC.2.2.1 k; omega
    let k1 : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
    have hle4' : (used c A (f k1)).card ≤ 4 := by
      have := rdeg_add_used_le_nine hM hd hc hA (f k1); have := hC.2.2.1 k1; omega
    have hrem : ({f k, f k1} : B) ∈ remaining M A := (hC.2.2.2 k k1).mpr (Or.inl rfl)
    have hna := no_add hA hmin hrem
    have h7 : 7 ≤ (used c A (f k)).card + (used c A (f k1)).card := by
      have := card_union_le (used c A (f k)) (used c A (f k1))
      rw [hna, card_univ, Fintype.card_fin] at this; exact this
    omega
  -- Permute colors so used(f 0) has mask 15 or 7
  obtain ⟨e, he0⟩ := exists_perm_u0 (used c A (f 0)) (hu_card 0)
  let U : Fin 6 → Finset I := fun k => (used c A (f k)).map e.toEmbedding
  let u : Fin 6 → Nat := fun k => mask7 (U k)
  have hu_valid : ∀ k : Fin 6, u k ∈ c6ValidU := by
    intro k
    simp only [c6ValidU, List.mem_filter, List.mem_range, u, popc7_mask7, U, card_map]
    refine ⟨Nat.lt_succ_of_le (mask7_lt _), ?_⟩
    rcases hu_card k with h | h <;> simp [h]
  have hu_or : ∀ k : Fin 6, (u k ||| u ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = 127 := by
    intro k
    let k1 : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
    have hrem : ({f k, f k1} : B) ∈ remaining M A := (hC.2.2.2 k k1).mpr (Or.inl rfl)
    have hna := no_add hA hmin hrem
    have hU : U k ∪ U k1 = univ := by
      ext j
      simp only [U, mem_union, mem_map, Equiv.coe_toEmbedding, mem_univ, iff_true]
      have hmem : e.symm j ∈ used c A (f k) ∪ used c A (f k1) := hna ▸ mem_univ _
      rcases mem_union.mp hmem with h | h
      · exact Or.inl ⟨e.symm j, h, e.apply_symm_apply j⟩
      · exact Or.inr ⟨e.symm j, h, e.apply_symm_apply j⟩
    have hbeq := mask7_or_eq_127 (U k) (U k1)
    simp only [hU, decide_true, beq_iff_eq] at hbeq
    exact hbeq
  -- Now prove c6CheckTuple (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = true!
  -- First prove for every k, every absorbed edge ({f k, z}, col) ∈ A with col ∈ F(f (k+1)) or F(f (k-1)) satisfies the check!
  have hcheck : c6CheckTuple (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = true := by
    -- Helper: prove each k's okK = true
    have hokK : ∀ k : Fin 6,
        let need := 2 * (used c A (f k)).card - 6
        need ≤ ((used c A (f k)).filter fun col =>
          let kp : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
          let km : Fin 6 := ⟨(k.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
          let tp := col ∉ used c A (f kp)
          let tm := col ∉ used c A (f km)
          (¬ tp ∧ ¬ tm) ∨ ∃ off : Fin 3,
            let offv := off.val + 2
            let z : Fin 6 := ⟨(k.val + offv) % 6, Nat.mod_lt _ (by omega)⟩
            col ∈ used c A (f z) ∧
            ((univ : Finset I) \ used c A (f k)) ⊆ used c A (f z) ∧
            (tp → offv ≠ 2) ∧ (tm → offv ≠ 4) ∧
            (tp → ∀ y : Fin 6, ({f z, f y} : B) ∈ remaining M A → y ≠ kp → col ∈ used c A (f y)) ∧
            (tm → ∀ y : Fin 6, ({f z, f y} : B) ∈ remaining M A → y ≠ km → col ∈ used c A (f y))).card := by
      intro k
      have hac : 2 * (used c A (f k)).card - 6 ≤ ac A (f k) := by
        have := ac_ge_of_rdeg_used hM hc hA (f k); have := hC.2.2.1 k; omega
      have hpc_card : (pc A (f k)).card = ac A (f k) := by
        unfold pc
        exact card_image_of_injOn fun a ha b hb he => by
          by_contra hn
          exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
            (mem_filter.mp ha).2 (mem_filter.mp hb).2
      rw [← hpc_card] at hac
      refine hac.trans (card_le_card ?_)
      intro col hcol
      simp only [mem_filter]
      refine ⟨mem_union_right _ hcol, ?_⟩
      obtain ⟨p, hpA, hfk_p, rfl⟩ := mem_pc.mp hcol
      obtain ⟨z, hzk, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hfk_p
      have hpA' : (({f k, z} : B), p.2) ∈ A := by
        have : p = ({f k, z}, p.2) := Prod.ext hpe rfl
        rwa [← this]
      let kp : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
      let km : Fin 6 := ⟨(k.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
      by_cases htrig : p.2 ∉ used c A (f kp) ∨ p.2 ∉ used c A (f km)
      · right
        have hkpR : ({f k, f kp} : B) ∈ remaining M A := (hC.2.2.2 k kp).mpr (Or.inl rfl)
        have hkmR : ({f k, f km} : B) ∈ remaining M A := by
          refine (hC.2.2.2 k km).mpr (Or.inr ?_)
          have hk := k.isLt; simp only [km]; omega
        -- rdeg z >= 4 and F(f k) subset used(z)
        have hrz4 : 4 ≤ rdeg M A z := by
          rcases htrig with htp | htm
          · have hge := (swap_rdeg_ge hA hmin (by simpa [pair_comm] using hkpR) hpA' htp).2
            have := hC.2.2.1 kp; omega
          · have hge := (swap_rdeg_ge hA hmin (by simpa [pair_comm] using hkmR) hpA' htm).2
            have := hC.2.2.1 km; omega
        have hFk_sub : (univ : Finset I) \ used c A (f k) ⊆ used c A z := by
          intro j hj
          have hu : used c A (f k) ∪ used c A z = univ := by
            rcases htrig with htp | htm
            · exact recolor_used_univ hA hmin (by simpa [pair_comm] using hkpR) hpA' htp
            · exact recolor_used_univ hA hmin (by simpa [pair_comm] using hkmR) hpA' htm
          have hm : j ∈ used c A (f k) ∪ used c A z := hu ▸ mem_univ j
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hj).2
        have hz_not_R_k : ({z, f k} : B) ∉ remaining M A := fun h =>
          (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, hpA', pair_comm (f k) z⟩)
        -- z cannot be in W!
        have hzC : z ∈ C := by
          by_contra hzW'
          have hzW : z ∈ W := mem_sdiff.mpr ⟨mem_univ z, hzW'⟩
          have hz_kp : ({z, f kp} : B) ∈ remaining M A := hW_parity z hzW hrz4 k hz_not_R_k
          -- F(f kp) subset used z, disjoint from F(f k) subset used z -> |used z| >= 6 -> rdeg z <= 3!
          have hFkp_sub : (univ : Finset I) \ used c A (f kp) ⊆ used c A z := by
            intro j hj
            have hna := no_add hA hmin hz_kp
            exact (mem_union.mp (hna ▸ mem_univ j)).resolve_right (mem_sdiff.mp hj).2
          have hdisj := free_disj_of_rem hA hmin hkpR
          have hc1 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 k)
          have hc2 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 kp)
          have h6 : 6 ≤ (used c A z).card := by
            have := card_le_card (union_subset hFk_sub hFkp_sub)
            rw [card_union_of_disjoint hdisj] at this; omega
          have h9 := rdeg_add_used_le_nine hM hd hc hA z
          omega
        obtain ⟨jz, _, rfl⟩ := mem_image.mp hzC
        -- Since z ≠ f k and {f k, f jz} ∉ remaining M A, offset of jz from k is in {2, 3, 4}
        have hdiff_ne0 : (jz.val + 6 - k.val) % 6 ≠ 0 := by
          intro h; apply hzk; congr 1; apply Fin.ext; have := jz.isLt; have := k.isLt; omega
        have hdiff_ne1 : (jz.val + 6 - k.val) % 6 ≠ 1 := by
          intro h
          have h1 : (k.val + 1) % 6 = jz.val := by have := jz.isLt; have := k.isLt; omega
          exact hz_not_R_k (by rw [pair_comm]; exact (hC.2.2.2 k jz).mpr (Or.inl h1))
        have hdiff_ne5 : (jz.val + 6 - k.val) % 6 ≠ 5 := by
          intro h
          have h5 : (jz.val + 1) % 6 = k.val := by have := jz.isLt; have := k.isLt; omega
          exact hz_not_R_k (by rw [pair_comm]; exact (hC.2.2.2 k jz).mpr (Or.inr h5))
        have hoff_range : 2 ≤ (jz.val + 6 - k.val) % 6 ∧ (jz.val + 6 - k.val) % 6 ≤ 4 := by omega
        let off : Fin 3 := ⟨(jz.val + 6 - k.val) % 6 - 2, by omega⟩
        have hjz_eq : (⟨(k.val + (off.val + 2)) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = jz := by
          apply Fin.ext; simp only [off]; have := jz.isLt; have := k.isLt; omega
        refine ⟨off, ?_⟩
        change p.2 ∈ used c A (f _) ∧ _
        rw [hjz_eq]
        refine ⟨mem_union_right _ (mem_pc.mpr ⟨_, hpA', by simp, rfl⟩), hFk_sub, ?_, ?_, ?_, ?_⟩
        · intro htp hoff2
          have hjz_adj_kp : ({f jz, f kp} : B) ∈ remaining M A := by
            refine (hC.2.2.2 jz kp).mpr (Or.inr ?_)
            have := jz.isLt; have := k.isLt; simp only [kp, off] at hoff2 ⊢; omega
          have hFkp_sub : (univ : Finset I) \ used c A (f kp) ⊆ used c A (f jz) := by
            intro j hj
            have hna := no_add hA hmin hjz_adj_kp
            exact (mem_union.mp (hna ▸ mem_univ j)).resolve_right (mem_sdiff.mp hj).2
          have hdisj := free_disj_of_rem hA hmin hkpR
          have hc1 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 k)
          have hc2 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 kp)
          have h6 : 6 ≤ (used c A (f jz)).card := by
            have := card_le_card (union_subset hFk_sub hFkp_sub)
            rw [card_union_of_disjoint hdisj] at this; omega
          have h9 := rdeg_add_used_le_nine hM hd hc hA (f jz)
          have := hC.2.2.1 jz; omega
        · intro htm hoff4
          have hjz_adj_km : ({f jz, f km} : B) ∈ remaining M A := by
            refine (hC.2.2.2 jz km).mpr (Or.inl ?_)
            have := jz.isLt; have := k.isLt; simp only [km, off] at hoff4 ⊢; omega
          have hFkm_sub : (univ : Finset I) \ used c A (f km) ⊆ used c A (f jz) := by
            intro j hj
            have hna := no_add hA hmin hjz_adj_km
            exact (mem_union.mp (hna ▸ mem_univ j)).resolve_right (mem_sdiff.mp hj).2
          have hdisj := free_disj_of_rem hA hmin hkmR
          have hc1 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 k)
          have hc2 := free_card_ge_three_of_rdeg5 hM hd hc hA (hC.2.2.1 km)
          have h6 : 6 ≤ (used c A (f jz)).card := by
            have := card_le_card (union_subset hFk_sub hFkm_sub)
            rw [card_union_of_disjoint hdisj] at this; omega
          have h9 := rdeg_add_used_le_nine hM hd hc hA (f jz)
          have := hC.2.2.1 jz; omega
        · intro htp y hy hyne
          exact no_two_add_after_drop hA hmin hpA' hkpR htp hy (fun h => hyne (hC.2.1 h))
        · intro htm y hy hyne
          exact no_two_add_after_drop hA hmin hpA' hkmR htm hy (fun h => hyne (hC.2.1 h))
      · push Not at htrig
        exact Or.inl ⟨not_not.mpr htrig.1, not_not.mpr htrig.2⟩
    -- Clean bridge using hoisted c6CntC / c6GoodC / c6OkK!
    let us := #[u 0, u 1, u 2, u 3, u 4, u 5]
    have hus : ∀ j : Fin 6, us[j.val]! = u j := fun j => by fin_cases j <;> rfl
    have hcnt_eq : ∀ (k : Fin 6) (n : Nat) (hn : n ≤ 7) (acc : Nat),
        c6CntC us k.val n acc = acc + ((univ : Finset I).filter fun j => j.val < n ∧ c6GoodC us k.val j.val = true).card := by
      intro k n
      induction n with
      | zero => intro _ acc; simp [c6CntC]
      | succ n ih =>
        intro hn acc
        let jn : I := ⟨n, by omega⟩
        have hsplit : ((univ : Finset I).filter fun j => j.val < n + 1 ∧ c6GoodC us k.val j.val = true) =
            (if c6GoodC us k.val n = true then insert jn else id)
              ((univ : Finset I).filter fun j => j.val < n ∧ c6GoodC us k.val j.val = true) := by
          ext j
          by_cases hg : c6GoodC us k.val n = true
          · simp only [hg, ↓reduceIte, mem_filter, mem_univ, true_and, mem_insert]
            constructor
            · intro ⟨h1, h2⟩
              by_cases he : j.val = n
              · exact Or.inl (Fin.ext he)
              · exact Or.inr ⟨by omega, h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨Nat.lt_succ_self n, hg⟩
              · exact ⟨by omega, h2⟩
          · have hgf : c6GoodC us k.val n = false := Bool.eq_false_iff.mpr hg
            simp only [hgf, Bool.false_eq_true, ↓reduceIte, id_eq, mem_filter, mem_univ, true_and]
            constructor
            · intro ⟨h1, h2⟩
              have hne : j.val ≠ n := fun h => hg (by rwa [← h])
              exact ⟨by omega, h2⟩
            · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        have hnotmem : jn ∉ (univ : Finset I).filter fun j => j.val < n ∧ c6GoodC us k.val j.val = true := by
          simp [jn]
        unfold c6CntC
        rw [ih (by omega), hsplit]
        by_cases hg : c6GoodC us k.val n = true
        · simp only [hg, ↓reduceIte, card_insert_of_notMem hnotmem]; omega
        · have hgf : c6GoodC us k.val n = false := Bool.eq_false_iff.mpr hg
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, id_eq]
    have hok_bool : ∀ k : Fin 6, c6OkK us k.val = true := by
      intro k
      have hk := hokK k
      unfold c6OkK
      rw [hus k, popc7_mask7, card_map]
      by_cases hneed0 : 2 * (used c A (f k)).card - 6 = 0
      · simp [hneed0]
      · simp only [beq_iff_eq, hneed0, ↓reduceIte, decide_eq_true_eq]
        rw [hcnt_eq k 7 (le_refl 7) 0, zero_add]
        refine hk.trans ?_
        refine card_le_card_of_injOn (fun col => e col) ?_ (fun a _ b _ h => e.injective h)
        intro col hcol
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hcol ⊢
        refine ⟨(e col).isLt, ?_⟩
        obtain ⟨hcolU, hgood⟩ := hcol
        have hmemU : e col ∈ U k := mem_map.mpr ⟨col, hcolU, rfl⟩
        have hbitk : ((us[k.val]! &&& (1 <<< (e col).val)) == 0) = false := by
          rw [hus k]
          have hb := mask7_bit (U k) (e col)
          simp only [hmemU, decide_true, bne_iff_ne, ne_eq] at hb
          simpa [u] using hb
        let kp : Fin 6 := ⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
        let km : Fin 6 := ⟨(k.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
        have htp_eq : (((127 - us[kp.val]!) &&& (1 <<< (e col).val)) != 0) =
            decide (col ∉ used c A (f kp)) := by
          rw [hus kp]; change (((127 - mask7 (U kp)) &&& (1 <<< (e col).val)) != 0) = _
          rw [mask7_sdiff_univ, mask7_bit]; congr 1; simp [U]
        have htm_eq : (((127 - us[km.val]!) &&& (1 <<< (e col).val)) != 0) =
            decide (col ∉ used c A (f km)) := by
          rw [hus km]; change (((127 - mask7 (U km)) &&& (1 <<< (e col).val)) != 0) = _
          rw [mask7_sdiff_univ, mask7_bit]; congr 1; simp [U]
        dsimp only [c6GoodC]
        rw [hbitk]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (if !(((127 - us[kp.val]!) &&& (1 <<< (e col).val)) != 0) &&
                   !(((127 - us[km.val]!) &&& (1 <<< (e col).val)) != 0) then true
                else _) = true
        rw [htp_eq, htm_eq]
        rcases hgood with ⟨h1, h2⟩ | ⟨off, hcz, hfkz, hno2, hno4, hl3p, hl3m⟩
        · rw [decide_eq_false h1, decide_eq_false h2]; rfl
        · by_cases hnt : (!decide (col ∉ used c A (f kp)) && !decide (col ∉ used c A (f km))) = true
          · simp only [hnt, ↓reduceIte]
          · rw [Bool.eq_false_iff.mpr hnt]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hoff_ok : c6ChkOff us k.val (127 - us[k.val]!) (e col).val
                (decide (col ∉ used c A (f kp))) (decide (col ∉ used c A (f km))) (off.val + 2) = true := by
              dsimp only [c6ChkOff]
              let z : Fin 6 := ⟨(k.val + (off.val + 2)) % 6, Nat.mod_lt _ (by omega)⟩
              have hz_bit : ((us[(k.val + (off.val + 2)) % 6]! &&& (1 <<< (e col).val)) == 0) = false := by
                change ((us[z.val]! &&& (1 <<< (e col).val)) == 0) = false
                rw [hus z]
                have hb := mask7_bit (U z) (e col)
                have hm : e col ∈ U z := mem_map.mpr ⟨col, hcz, rfl⟩
                simp only [hm, decide_true, bne_iff_ne, ne_eq] at hb
                simpa [u] using hb
              have hfk_sub : (((127 - us[k.val]!) &&& us[(k.val + (off.val + 2)) % 6]!) != (127 - us[k.val]!)) = false := by
                change (((127 - us[k.val]!) &&& us[z.val]!) != (127 - us[k.val]!)) = false
                rw [hus k, hus z]
                change (((127 - mask7 (U k)) &&& mask7 (U z)) != (127 - mask7 (U k))) = false
                rw [mask7_sdiff_univ]
                have hsubU : (univ : Finset I) \ U k ⊆ U z := by
                  intro j hj
                  have hne : e.symm j ∉ used c A (f k) := by
                    intro hm; exact (mem_sdiff.mp hj).2 (mem_map.mpr ⟨e.symm j, hm, e.apply_symm_apply j⟩)
                  have hm2 := hfkz (mem_sdiff.mpr ⟨mem_univ _, hne⟩)
                  exact mem_map.mpr ⟨e.symm j, hm2, e.apply_symm_apply j⟩
                have hs := mask7_subset_iff ((univ : Finset I) \ U k) (U z)
                simp only [hsubU, decide_true, beq_iff_eq] at hs
                simp [hs]
              have htp2 : (decide (col ∉ used c A (f kp)) && (off.val + 2 == 2)) = false := by
                by_cases h : col ∉ used c A (f kp)
                · simp [h, beq_eq_false_iff_ne.mpr (hno2 h)]
                · simp [h]
              have htm4 : (decide (col ∉ used c A (f km)) && (off.val + 2 == 4)) = false := by
                by_cases h : col ∉ used c A (f km)
                · simp [h, beq_eq_false_iff_ne.mpr (hno4 h)]
                · simp [h]
              simp only [hz_bit, hfk_sub, htp2, htm4, Bool.false_eq_true, ↓reduceIte]
              let y1 : Fin 6 := ⟨(z.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
              let y2 : Fin 6 := ⟨(z.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
              have hy1R : ({f z, f y1} : B) ∈ remaining M A := by
                refine (hC.2.2.2 z y1).mpr (Or.inr ?_)
                have := z.isLt; simp only [y1]; omega
              have hy2R : ({f z, f y2} : B) ∈ remaining M A := (hC.2.2.2 z y2).mpr (Or.inl rfl)
              have hok1 : (if decide (col ∉ used c A (f kp)) = true then
                  (y1.val == kp.val || (us[y1.val]! &&& (1 <<< (e col).val)) != 0) &&
                  (y2.val == kp.val || (us[y2.val]! &&& (1 <<< (e col).val)) != 0) else true) = true := by
                split_ifs with htp
                · rw [decide_eq_true_eq] at htp
                  have ha : (y1.val == kp.val || (us[y1.val]! &&& (1 <<< (e col).val)) != 0) = true := by
                    by_cases hy : y1 = kp
                    · simp [hy]
                    · rw [hus y1, mask7_bit]
                      have hm : e col ∈ U y1 := mem_map.mpr ⟨col, hl3p htp y1 hy1R hy, rfl⟩
                      simp [hm]
                  have hb : (y2.val == kp.val || (us[y2.val]! &&& (1 <<< (e col).val)) != 0) = true := by
                    by_cases hy : y2 = kp
                    · simp [hy]
                    · rw [hus y2, mask7_bit]
                      have hm : e col ∈ U y2 := mem_map.mpr ⟨col, hl3p htp y2 hy2R hy, rfl⟩
                      simp [hm]
                  simp [ha, hb]
                · rfl
              have hok2 : (if decide (col ∉ used c A (f km)) = true then
                  (y1.val == km.val || (us[y1.val]! &&& (1 <<< (e col).val)) != 0) &&
                  (y2.val == km.val || (us[y2.val]! &&& (1 <<< (e col).val)) != 0) else true) = true := by
                split_ifs with htm
                · rw [decide_eq_true_eq] at htm
                  have ha : (y1.val == km.val || (us[y1.val]! &&& (1 <<< (e col).val)) != 0) = true := by
                    by_cases hy : y1 = km
                    · simp [hy]
                    · rw [hus y1, mask7_bit]
                      have hm : e col ∈ U y1 := mem_map.mpr ⟨col, hl3m htm y1 hy1R hy, rfl⟩
                      simp [hm]
                  have hb : (y2.val == km.val || (us[y2.val]! &&& (1 <<< (e col).val)) != 0) = true := by
                    by_cases hy : y2 = km
                    · simp [hy]
                    · rw [hus y2, mask7_bit]
                      have hm : e col ∈ U y2 := mem_map.mpr ⟨col, hl3m htm y2 hy2R hy, rfl⟩
                      simp [hm]
                  simp [ha, hb]
                · rfl
              exact Bool.and_eq_true_iff.mpr ⟨hok1, hok2⟩
            rcases (show off.val = 0 ∨ off.val = 1 ∨ off.val = 2 by omega) with h0 | h1 | h2
            · rw [h0] at hoff_ok; simp only [Nat.zero_add] at hoff_ok; simp only [hoff_ok, Bool.true_or]
            · rw [h1] at hoff_ok; change c6ChkOff _ _ _ _ _ _ 3 = true at hoff_ok; simp only [hoff_ok, Bool.or_true, Bool.true_or]
            · rw [h2] at hoff_ok; change c6ChkOff _ _ _ _ _ _ 4 = true at hoff_ok; simp only [hoff_ok, Bool.or_true]
    unfold c6CheckTuple
    have h0 : c6OkK us 0 = true := hok_bool 0
    have h1 : c6OkK us 1 = true := hok_bool 1
    have h2 : c6OkK us 2 = true := hok_bool 2
    have h3 : c6OkK us 3 = true := hok_bool 3
    have h4 : c6OkK us 4 = true := hok_bool 4
    have h5 : c6OkK us 5 = true := hok_bool 5
    change (c6OkK us 0 && c6OkK us 1 && c6OkK us 2 && c6OkK us 3 && c6OkK us 4 && c6OkK us 5) = true
    rw [h0, h1, h2, h3, h4, h5]; rfl
  -- Contradict c6NoSolution_true!
  have hmem0 : u 0 ∈ ([15, 7] : List Nat) := by
    change mask7 (U 0) ∈ [15, 7]
    rw [he0]
    split_ifs <;> simp
  have hfalse : (!c6CheckTuple (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)) = true := by
    have hall := c6NoSolution_true
    unfold c6NoSolution at hall
    have h0 := List.all_eq_true.mp hall (u 0) hmem0
    have h1 := List.all_eq_true.mp h0 (u 1) (hu_valid 1)
    have hor0 : (u 0 ||| u 1) = 127 := hu_or 0
    simp only [hor0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 (u 2) (hu_valid 2)
    have hor1 : (u 1 ||| u 2) = 127 := hu_or 1
    simp only [hor1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 (u 3) (hu_valid 3)
    have hor2 : (u 2 ||| u 3) = 127 := hu_or 2
    simp only [hor2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 (u 4) (hu_valid 4)
    have hor3 : (u 3 ||| u 4) = 127 := hu_or 3
    simp only [hor3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h4
    have h5 := List.all_eq_true.mp h4 (u 5) (hu_valid 5)
    have hor4 : (u 4 ||| u 5) = 127 := hu_or 4
    have hor5 : (u 5 ||| u 0) = 127 := hu_or 5
    simp only [hor4, hor5, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h5
    exact h5
  rw [hcheck] at hfalse
  simp at hfalse

-- ============================================================
-- Chordless cycle extraction & CanAbsorb bridge!
-- ============================================================


end E19H4Absorb7Pd8

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro L M hM hd c hc A hA hmin
  exact ⟨fun f hC => E19H4Absorb7Pd8.no_c6 hM hd hc hA hmin hC,
         fun f hC => E19H4Absorb7Pd8.no_c7 hM hd hc hA hmin hC⟩
