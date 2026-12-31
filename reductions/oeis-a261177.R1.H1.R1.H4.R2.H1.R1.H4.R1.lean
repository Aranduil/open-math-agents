import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1

/- Side-nine diagonal-frame reduction (H4: 60@(0,0), 72@(8,8), 80@(0,8)). Credit @Magicalliuning, AI-assisted.
Uses seven certified integer dual/Stage-2 certificates to lock 36 into {(0,1),(1,0)}, 30 into {(6,8),(7,8),(8,6),(8,7)},
40 into {(7,0),(8,0),(8,1)}, and eliminate the two (30=(8,6), 40=(7,0)) frames, splitting the surviving 22 6-pin frames
into the 12 core frames (H1: 30 in {(7,8),(8,7)}) and the 10 secondary frames (H2: 30 in {(6,8),(8,6)}). -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H4_R1
open Finset

private def nthD {α : Type} (xs : List α) (i : Nat) (dflt : α) : α :=
  match xs, i with
  | [], _ => dflt
  | a :: _, 0 => a
  | _ :: as, k + 1 => nthD as k dflt
private def sumFN (f : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => f x + sumFN f xs
private def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs
private def sumElem {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumElem f xs
private theorem sumFN_cons (f : Nat → Int) (x : Nat) (xs : List Nat) :
    sumFN f (x :: xs) = f x + sumFN f xs := rfl
private theorem sumFN_append (f : Nat → Int) (xs ys : List Nat) :
    sumFN f (xs ++ ys) = sumFN f xs + sumFN f ys := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega
private theorem sumFN_add (f g : Nat → Int) (xs : List Nat) :
    sumFN (fun x => f x + g x) xs = sumFN f xs + sumFN g xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega
private theorem sumFN_sub (f g : Nat → Int) (xs : List Nat) :
    sumFN (fun x => f x - g x) xs = sumFN f xs - sumFN g xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega
private theorem sumFN_mul_left (c : Int) (f : Nat → Int) (xs : List Nat) :
    sumFN (fun x => c * f x) xs = c * sumFN f xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih, Int.mul_add]
private theorem sumFN_zero (xs : List Nat) : sumFN (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ as ih => simp [sumFN, ih]
private theorem sumFN_congr {f g : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → f x = g x) : sumFN f xs = sumFN g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumFN]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem sumFN_le_sumFN {f g : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumFN f xs ≤ sumFN g xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumFN]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega
private theorem sumFN_nonneg {f : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → 0 ≤ f x) : 0 ≤ sumFN f xs := by
  simpa [sumFN_zero] using sumFN_le_sumFN h
private theorem sumFN_single_le {f : Nat → Int} {xs : List Nat} {x : Nat}
    (hnn : ∀ y, y ∈ xs → 0 ≤ f y) (hx : x ∈ xs) : f x ≤ sumFN f xs := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [sumFN]
    cases hx with
    | head =>
      have has := sumFN_nonneg (fun y hy => hnn y (List.Mem.tail _ hy))
      omega
    | tail _ htl =>
      have ha := hnn a (List.Mem.head _)
      have hih := ih (fun y hy => hnn y (List.Mem.tail _ hy)) htl
      omega
private theorem sumFN_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    sumFN (fun x => sumFN (fun y => f x y) ys) xs =
    sumFN (fun y => sumFN (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [sumFN, sumFN_zero]
  | cons a as ih =>
    simp only [sumFN, ih]
    rw [← sumFN_add]
private theorem sumElem_add {α : Type} (f g : α → Int) (xs : List α) :
    sumElem (fun x => f x + g x) xs = sumElem f xs + sumElem g xs := by
  induction xs with
  | nil => simp [sumElem]
  | cons a as ih => simp [sumElem, ih]; omega
private theorem sumElem_nonneg {α : Type} {f : α → Int} {xs : List α}
    (h : ∀ x, x ∈ xs → 0 ≤ f x) : 0 ≤ sumElem f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumElem]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega
private theorem sumElem_le_sumElem {α : Type} {f g : α → Int} {xs : List α}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumElem f xs ≤ sumElem g xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumElem]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega
private theorem sumElem_congr {α : Type} {f g : α → Int} {xs : List α}
    (h : ∀ x, x ∈ xs → f x = g x) : sumElem f xs = sumElem g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumElem]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
private theorem sumI_eq_sumFN (xs : List Int) :
    sumI xs = sumFN (fun i => nthD xs i 0) (List.range xs.length) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumI, List.length_cons]
    rw [List.range_succ_eq_map, sumFN_cons]
    have hmap : ∀ (l : List Nat),
        sumFN (fun i => nthD (a :: as) i 0) (l.map (· + 1)) =
        sumFN (fun i => nthD as i 0) l := by
      intro l
      induction l with
      | nil => rfl
      | cons k ks ihk => simp only [List.map_cons, sumFN, nthD, ihk]
    rw [hmap, ← ih]; rfl
private theorem all_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.all p = true) (hx : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hx with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl
private theorem mem_nthD {α : Type} (xs : List α) (i : Nat) (dflt : α) (hi : i < xs.length) :
    nthD xs i dflt ∈ xs := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => exact List.Mem.head _
    | succ k => exact List.Mem.tail _ (ih k (Nat.lt_of_succ_lt_succ hi))
private def isNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isNodupB xs
private theorem contains_eq_true_iff (xs : List Nat) (x : Nat) :
    xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by rw [List.contains_nil] at h; cases h), (fun h => by cases h)⟩
  | cons a as ih =>
    rw [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)
private theorem isNodupB_sound {xs : List Nat} (h : isNodupB xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    simp only [isNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have := (contains_eq_true_iff as a).mpr hmem
    rw [h.1] at this; cases this
private theorem sumFN_sublist_le {f : Nat → Int} {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ x, x ∈ xs → x ∈ ys)
    (hnn : ∀ y, y ∈ ys → 0 ≤ f y) :
    sumFN f xs ≤ sumFN f ys := by
  induction xs generalizing ys with
  | nil => exact sumFN_nonneg hnn
  | cons a as ih =>
    have hnd_a := List.nodup_cons.mp hnd
    have ha_in : a ∈ ys := hsub a (List.Mem.head _)
    have hsplit : ∀ (zs : List Nat), a ∈ zs →
        ∃ rest, (∀ y, y ∈ rest → y ∈ zs) ∧ (∀ y, y ∈ zs → y = a ∨ y ∈ rest) ∧
        sumFN f zs = f a + sumFN f rest := by
      intro zs hmem
      induction zs with
      | nil => cases hmem
      | cons z zs ihz =>
        cases hmem with
        | head =>
          exact ⟨zs, fun _ hy => List.Mem.tail _ hy, fun _ hy => by
            cases hy with | head => exact Or.inl rfl | tail _ h => exact Or.inr h, rfl⟩
        | tail _ htl =>
          obtain ⟨rest, hsub_r, hcov_r, hsum_r⟩ := ihz htl
          refine ⟨z :: rest, ?_, ?_, ?_⟩
          · intro y hy
            cases hy with
            | head => exact List.Mem.head _
            | tail _ h => exact List.Mem.tail _ (hsub_r y h)
          · intro y hy
            cases hy with
            | head => exact Or.inr (List.Mem.head _)
            | tail _ h =>
              rcases hcov_r y h with rfl | hr
              · exact Or.inl rfl
              · exact Or.inr (List.Mem.tail _ hr)
          · simp only [sumFN, hsum_r]; omega
    obtain ⟨rest, hsub_r, hcov_r, hsum_r⟩ := hsplit ys ha_in
    rw [sumFN_cons, hsum_r]
    have hsub_as : ∀ x, x ∈ as → x ∈ rest := by
      intro x hx
      rcases hcov_r x (hsub x (List.Mem.tail _ hx)) with rfl | hr
      · exact absurd hx hnd_a.1
      · exact hr
    have hih := ih hnd_a.2 hsub_as (fun y hy => hnn y (hsub_r y hy))
    omega
private theorem sumFN_eq_of_nodup_same {f : Nat → Int} {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    sumFN f xs = sumFN f ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b _ => cases (hiff b).mpr (List.Mem.head _)
  | cons a as ih =>
    have hxa := List.nodup_cons.mp hx
    have ha_in : a ∈ ys := (hiff a).mp (List.Mem.head _)
    have hsplit : ∀ (zs : List Nat), zs.Nodup → a ∈ zs →
        ∃ rest, rest.Nodup ∧ a ∉ rest ∧ (∀ y, y ∈ zs ↔ y = a ∨ y ∈ rest) ∧
        sumFN f zs = f a + sumFN f rest := by
      intro zs hndz hmem
      induction zs with
      | nil => cases hmem
      | cons z zs ihz =>
        have hza := List.nodup_cons.mp hndz
        cases hmem with
        | head => exact ⟨zs, hza.2, hza.1, fun _ => List.mem_cons, rfl⟩
        | tail _ htl =>
          obtain ⟨rest, hrnd, hanr, hiff_r, hsum_r⟩ := ihz hza.2 htl
          have hzr : z ∉ rest := fun h => hza.1 ((hiff_r z).mpr (Or.inr h))
          refine ⟨z :: rest, List.nodup_cons.mpr ⟨hzr, hrnd⟩, ?_, ?_, ?_⟩
          · intro h
            cases h with
            | head => exact hza.1 htl
            | tail _ h2 => exact hanr h2
          · intro y
            constructor
            · intro hy'
              cases hy' with
              | head => exact Or.inr (List.Mem.head _)
              | tail _ h =>
                rcases (hiff_r y).mp h with rfl | hr
                · exact Or.inl rfl
                · exact Or.inr (List.Mem.tail _ hr)
            · rintro (rfl | hy')
              · exact List.Mem.tail _ htl
              · cases hy' with
                | head => exact List.Mem.head _
                | tail _ h => exact List.Mem.tail _ ((hiff_r y).mpr (Or.inr h))
          · simp only [sumFN, hsum_r]; omega
    obtain ⟨rest, hrnd, hanr, hiff_r, hsum_r⟩ := hsplit ys hy ha_in
    rw [sumFN_cons, hsum_r]
    have hiff_as : ∀ y, y ∈ as ↔ y ∈ rest := by
      intro y
      constructor
      · intro h
        have hne : y ≠ a := fun heq => hxa.1 (heq ▸ h)
        rcases (hiff_r y).mp ((hiff y).mp (List.Mem.tail _ h)) with rfl | hr
        · exact absurd rfl hne
        · exact hr
      · intro h
        have hne : y ≠ a := fun heq => hanr (heq ▸ h)
        cases (hiff y).mpr ((hiff_r y).mpr (Or.inr h)) with
        | head => exact absurd rfl hne
        | tail _ htl => exact htl
    have := ih hxa.2 hrnd hiff_as
    omega
private theorem remove_mem {ws : List Nat} {u : Nat} (hw : u ∈ ws) :
    ∃ rs : List Nat, rs.length + 1 = ws.length ∧ (∀ y, y ∈ ws → y = u ∨ y ∈ rs) := by
  induction ws with
  | nil => cases hw
  | cons w ws ihw =>
    cases hw with
    | head =>
      exact ⟨ws, rfl, fun y hy => by
        cases hy with | head => exact Or.inl rfl | tail _ h => exact Or.inr h⟩
    | tail _ ht =>
      obtain ⟨rs, hrl, hrc⟩ := ihw ht
      refine ⟨w :: rs, by simp; omega, fun y hy => ?_⟩
      cases hy with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ h =>
        rcases hrc y h with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (List.Mem.tail _ hr)
private theorem length_le_of_nodup_sub {us vs : List Nat}
    (hu : us.Nodup) (hs : ∀ x, x ∈ us → x ∈ vs) : us.length ≤ vs.length := by
  induction us generalizing vs with
  | nil => exact Nat.zero_le _
  | cons u us ihu =>
    have hua := List.nodup_cons.mp hu
    obtain ⟨rs, hrl, hrc⟩ := remove_mem (hs u (List.Mem.head _))
    have hs' : ∀ x, x ∈ us → x ∈ rs := by
      intro x hx'
      rcases hrc x (hs x (List.Mem.tail _ hx')) with rfl | hr
      · exact absurd hx' hua.1
      · exact hr
    have := ihu hua.2 hs'
    simp; omega
private theorem sumFN_nodup_subset_eq {f : Nat → Int} {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hlen : xs.length = ys.length)
    (hsub : ∀ a, a ∈ xs → a ∈ ys) : sumFN f xs = sumFN f ys := by
  have hiff : ∀ a, a ∈ xs ↔ a ∈ ys := by
    intro a
    refine ⟨hsub a, fun ha => ?_⟩
    by_cases hax : a ∈ xs
    · exact hax
    · exfalso
      obtain ⟨rs, hrl, hrc⟩ := remove_mem ha
      have hsr : ∀ x, x ∈ xs → x ∈ rs := by
        intro x hx'
        rcases hrc x (hsub x hx') with rfl | hr
        · exact absurd hx' hax
        · exact hr
      have := length_le_of_nodup_sub hx hsr
      omega
  exact sumFN_eq_of_nodup_same hx hy hiff
private theorem nodup_map_on {xs : List Nat} {q : Nat → Nat}
    (hinj : ∀ a b, a ∈ xs → b ∈ xs → q a = q b → a = b) (hnd : xs.Nodup) :
    (xs.map q).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    have ha := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih (fun x y hx hy he =>
      hinj x y (List.Mem.tail _ hx) (List.Mem.tail _ hy) he) ha.2⟩
    intro hmem
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
    have := hinj b a (List.Mem.tail _ hb) (List.Mem.head _) heq
    exact ha.1 (this ▸ hb)
private theorem sumFN_bij {q qinv : Nat → Nat} {f : Nat → Int} {m : Nat}
    (hq : ∀ i, i < m → q i < m)
    (hli : ∀ i, i < m → qinv (q i) = i) :
    sumFN (fun i => f (q i)) (List.range m) = sumFN f (List.range m) := by
  have hmap : ∀ (l : List Nat),
      sumFN (fun i => f (q i)) l = sumFN f (l.map q) := by
    intro l; induction l with | nil => rfl | cons a as ih => simp [sumFN, ih]
  rw [hmap]
  apply sumFN_nodup_subset_eq
  · have hinj : ∀ a b, a ∈ List.range m → b ∈ List.range m → q a = q b → a = b := by
      intro a b ha hb heq
      have := congrArg qinv heq
      rwa [hli a (List.mem_range.mp ha), hli b (List.mem_range.mp hb)] at this
    exact nodup_map_on hinj List.nodup_range
  · exact List.nodup_range
  · simp
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact List.mem_range.mpr (hq i (List.mem_range.mp hi))
private def coord (x : Nat) : Int := 2 * (x : Int) - 8
private def radCell (s : Nat) : Int :=
  let rx := coord (s / 9)
  let cy := coord (s % 9)
  rx * rx + cy * cy
private def groupList (d : Nat) : List Nat :=
  (List.range 81).filter (fun i => (i + 1) % d == 0)
private def phi9 : List Int :=
  [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
private def W9 : List Int :=
  [81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have : 0 ≤ (-z) * (-z) := Int.mul_nonneg (by omega) (by omega)
    simpa [Int.neg_mul_neg] using this
private def penalty9 (q : Nat → Nat) (d : Nat) : Int :=
  if 1 < 81 / d then
    let sx := sumFN (fun i => coord (q i / 9)) (groupList d)
    let sy := sumFN (fun i => coord (q i % 9)) (groupList d)
    nthD phi9 d 0 * (sx * sx + sy * sy)
  else 0
private theorem penalty9_nonneg (q : Nat → Nat) (d : Nat) : 0 ≤ penalty9 q d := by
  unfold penalty9
  split
  · have hphi : 0 ≤ nthD phi9 d 0 := by
      have hall : phi9.all (fun x => decide (0 ≤ x)) = true := by rfl
      by_cases hd : d < phi9.length
      · exact of_decide_eq_true (all_mem (p := fun x => decide (0 ≤ x)) hall (mem_nthD phi9 d 0 hd))
      · have : ∀ (xs : List Int) (i : Nat), xs.length ≤ i → nthD xs i 0 = 0 := by
          intro xs i hi; induction xs generalizing i with
          | nil => cases i <;> rfl
          | cons _ _ ih => cases i with | zero => simp at hi | succ m => exact ih m (by simp at hi; omega)
        rw [this phi9 d (by omega)]
    exact Int.mul_nonneg hphi (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
  · exact Int.le_refl 0
private def scoreLHS (q : Nat → Nat) : Int :=
  sumFN (fun i => nthD W9 i 0 * radCell (q i)) (List.range 81) -
  sumFN (penalty9 q) (List.range 41)
private structure Bij81 where
  f : Nat → Nat
  inv : Nat → Nat
  flt : ∀ i, i < 81 → f i < 81
  invlt : ∀ s, s < 81 → inv s < 81
  li : ∀ i, i < 81 → inv (f i) = i
  ri : ∀ s, s < 81 → f (inv s) = s
private def ObeysPins (pins : List (Nat × Nat)) (q : Nat → Nat) : Prop :=
  ∀ p, p ∈ pins → q p.1 = p.2
private def ObeysForbids (forbs : List (Nat × Nat)) (q : Nat → Nat) : Prop :=
  ∀ p, p ∈ forbs → q p.1 ≠ p.2
private def maskOfAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => maskOfAux (acc ||| (1 <<< x)) xs
private def maskOf (L : List Nat) : Nat := maskOfAux 0 L
private theorem testBit_maskOfAux {acc : Nat} {L : List Nat} {k : Nat}
    (h : (maskOfAux acc L).testBit k = true) :
    acc.testBit k = true ∨ k ∈ L := by
  induction L generalizing acc with
  | nil => exact Or.inl h
  | cons x xs ih =>
    rcases ih h with h1 | h2
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hb
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have heq : k = x := by
          have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb.2
          omega
        exact Or.inr (heq ▸ List.Mem.head _)
    · exact Or.inr (List.Mem.tail _ h2)
private theorem mem_of_maskOf {L : List Nat} {m k : Nat} (heq : maskOf L = m) (h : m.testBit k = true) :
    k ∈ L := by
  rw [← heq] at h
  rcases testBit_maskOfAux h with h0 | hm
  · simp at h0
  · exact hm
private def checkShift : List Int → Int → List Int → Bool
  | [], _, _ => true
  | p :: ps, r, q :: qs => decide (p + r ≤ q) && checkShift ps r qs
  | _ :: _, _, [] => false
private theorem checkShift_sound {ps qs : List Int} {r : Int}
    (h : checkShift ps r qs = true) :
    ∀ z, z < ps.length → nthD ps z 0 + r ≤ nthD qs z 0 := by
  induction ps generalizing qs with
  | nil => intro _ hz; cases hz
  | cons p ps ih =>
    cases qs with
    | nil => simp [checkShift] at h
    | cons q qs =>
      simp only [checkShift, Bool.and_eq_true, decide_eq_true_eq] at h
      intro z hz
      cases z with
      | zero => exact h.1
      | succ k => exact ih h.2 k (Nat.lt_of_succ_lt_succ hz)
private def checkRowShift (p row q : List Int) : Bool :=
  match row with
  | [] => true
  | r :: rs =>
    match q with
    | [] => checkShift p r []
    | _ :: q' => checkShift p r q && checkRowShift p rs q'
private theorem checkRowShift_sound {p row q : List Int}
    (h : checkRowShift p row q = true) :
    ∀ z y, z < p.length → y < row.length →
      nthD p z 0 + nthD row y 0 ≤ nthD q (z + y) 0 := by
  induction row generalizing q with
  | nil => intro _ _ _ hy; cases hy
  | cons r rs ih =>
    intro z y hz hy
    cases q with
    | nil =>
      cases y with
      | zero =>
        simp only [nthD]
        exact checkShift_sound h z hz
      | succ _ =>
        cases p with
        | nil => cases hz
        | cons _ _ => cases h
    | cons q0 q' =>
      simp only [checkRowShift, Bool.and_eq_true] at h
      cases y with
      | zero => simpa [Nat.add_zero, nthD] using checkShift_sound h.1 z hz
      | succ k =>
        have hk := ih h.2 z k hz (Nat.lt_of_succ_lt_succ hy)
        have heq : z + (k + 1) = (z + k) + 1 := by omega
        rw [heq]; exact hk
private def allNonnegRow : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonnegRow xs
private theorem allNonnegRow_sound {xs : List Int} (h : allNonnegRow xs = true) :
    ∀ y, 0 ≤ nthD xs y 0 := by
  induction xs with
  | nil => intro y; cases y <;> simp [nthD]
  | cons a as ih =>
    simp only [allNonnegRow, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y
    cases y with
    | zero => exact h.1
    | succ k => exact ih h.2 k
private def checkLastAux (margin rate bias : Int) : Nat → List Int → Bool
  | _, [] => true
  | z, v :: vs =>
    let t := bias + 2 * (z : Int)
    decide (v ≤ margin + rate * (t * t)) && checkLastAux margin rate bias (z + 1) vs
private theorem checkLastAux_sound {margin rate bias : Int} {start : Nat} {vs : List Int}
    (h : checkLastAux margin rate bias start vs = true) :
    ∀ k, k < vs.length →
      nthD vs k 0 ≤ margin + rate * ((bias + 2 * ((start + k : Nat) : Int)) * (bias + 2 * ((start + k : Nat) : Int))) := by
  induction vs generalizing start with
  | nil => intro _ hk; cases hk
  | cons v vs ih =>
    simp only [checkLastAux, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    cases k with
    | zero => simpa [Nat.add_zero, nthD] using h.1
    | succ j =>
      have hj := ih h.2 j (Nat.lt_of_succ_lt_succ hk)
      have heq : start + 1 + j = start + (j + 1) := by omega
      rw [heq] at hj; exact hj
private def checkAxisAux (margin rate bias : Int) (curLen : Nat) :
    List (List Int) → List (List Int) → Bool
  | [], [last] => (last.length == curLen) && checkLastAux margin rate bias 0 last
  | r :: rs, p :: q :: qs =>
    (r.length == 9) && (p.length == curLen) && (q.length == curLen + 8) &&
    allNonnegRow r && checkRowShift p r q &&
    checkAxisAux margin rate bias (curLen + 8) rs (q :: qs)
  | _, _ => false
private def checkAxis (margin rate bias : Int) (rows pots : List (List Int)) : Bool :=
  match pots with
  | [p0] :: _ => decide (0 ≤ p0) && checkAxisAux margin rate bias 1 rows pots
  | _ => false
private def sumAxisRows (rows : List (List Int)) (cs : List Nat) : Int :=
  match rows, cs with
  | r :: rs, c :: cs' => nthD r c 0 + sumAxisRows rs cs'
  | _, _ => 0
private def sumListNat : List Nat → Nat
  | [] => 0
  | c :: cs' => c + sumListNat cs'
private theorem checkAxisAux_sound (margin rate bias : Int) (curLen : Nat)
    (rows pots : List (List Int))
    (h : checkAxisAux margin rate bias curLen rows pots = true)
    (cs : List Nat) (hcl : cs.length = rows.length) (hcb : ∀ c, c ∈ cs → c < 9)
    (acc : Int) (z : Nat)
    (hp : ∃ p ps, pots = p :: ps ∧ z < p.length ∧ acc ≤ nthD p z 0) :
    acc + sumAxisRows rows cs ≤
      margin + rate * ((bias + 2 * ((z + sumListNat cs : Nat) : Int)) * (bias + 2 * ((z + sumListNat cs : Nat) : Int))) := by
  induction rows generalizing curLen pots cs acc z with
  | nil =>
    cases pots with
    | nil => cases h
    | cons p ps =>
      cases ps with
      | nil =>
        cases cs with
        | nil =>
          simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at h
          rcases hp with ⟨p', ps', heq, hzl, hle⟩
          injection heq with hp' _
          subst hp'
          have hlast := checkLastAux_sound h.2 z hzl
          simp only [Nat.zero_add] at hlast
          simp only [sumAxisRows, sumListNat, Nat.add_zero, Int.add_zero]
          exact Int.le_trans hle hlast
        | cons _ _ => cases hcl
      | cons _ _ => cases h
  | cons r rs ih =>
    cases pots with
    | nil => cases h
    | cons p ps =>
      cases ps with
      | nil => cases h
      | cons q qs =>
        cases cs with
        | nil => cases hcl
        | cons c cs' =>
          simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨⟨⟨hrl, hpl⟩, hql⟩, _⟩, hshift⟩, hrest⟩
          rcases hp with ⟨p', ps', heq, hzl, hle⟩
          injection heq with hp' hps'
          subst hp' hps'
          have hc9 : c < 9 := hcb c (List.Mem.head _)
          have hst := checkRowShift_sound hshift z c hzl (by rw [hrl]; exact hc9)
          have hz_next : z + c < q.length := by omega
          have hacc_next : acc + nthD r c 0 ≤ nthD q (z + c) 0 := by omega
          have hih := ih (curLen + 8) (q :: qs) hrest cs' (by simp at hcl; exact hcl)
            (fun x hx => hcb x (List.Mem.tail _ hx)) (acc + nthD r c 0) (z + c)
            ⟨q, qs, rfl, hz_next, hacc_next⟩
          have hzc : z + c + sumListNat cs' = z + sumListNat (c :: cs') := by
            simp only [sumListNat]; omega
          have hsr : acc + nthD r c 0 + sumAxisRows rs cs' = acc + sumAxisRows (r :: rs) (c :: cs') := by
            simp only [sumAxisRows]; omega
          rw [hzc, hsr] at hih
          exact hih
private theorem checkAxisAux_rows_nonneg (margin rate bias : Int) (curLen : Nat)
    (rows pots : List (List Int))
    (h : checkAxisAux margin rate bias curLen rows pots = true) :
    ∀ j y, 0 ≤ nthD (nthD rows j []) y 0 := by
  induction rows generalizing curLen pots with
  | nil => intro j y; cases j <;> cases y <;> simp [nthD]
  | cons r rs ih =>
    cases pots with
    | nil => cases h
    | cons p ps =>
      cases ps with
      | nil => cases h
      | cons q qs =>
        simp only [checkAxisAux, Bool.and_eq_true] at h
        intro j y
        cases j with
        | zero => exact allNonnegRow_sound h.1.1.2 y
        | succ k => exact ih (curLen + 8) (q :: qs) h.2 k y
private theorem checkAxis_bound {margin rate bias : Int} {rows pots : List (List Int)}
    (h : checkAxis margin rate bias rows pots = true)
    (cs : List Nat) (hcl : cs.length = rows.length) (hcb : ∀ c, c ∈ cs → c < 9) :
    sumAxisRows rows cs ≤
      margin + rate * ((bias + 2 * (sumListNat cs : Int)) * (bias + 2 * (sumListNat cs : Int))) := by
  cases pots with
  | nil => cases h
  | cons p ps =>
    cases p with
    | nil => cases h
    | cons p0 p' =>
      cases p' with
      | cons _ _ => cases h
      | nil =>
        simp only [checkAxis, Bool.and_eq_true, decide_eq_true_eq] at h
        have h0 := checkAxisAux_sound margin rate bias 1 rows ([p0] :: ps) h.2 cs hcl hcb p0 0
          ⟨[p0], ps, rfl, Nat.succ_pos _, Int.le_refl p0⟩
        simp only [Nat.zero_add] at h0
        omega
private theorem checkAxis_rows_nonneg {margin rate bias : Int} {rows pots : List (List Int)}
    (h : checkAxis margin rate bias rows pots = true) :
    ∀ j y, 0 ≤ nthD (nthD rows j []) y 0 := by
  cases pots with
  | nil => cases h
  | cons p ps =>
    cases p with
    | nil => cases h
    | cons p0 p' =>
      cases p' with
      | cons _ _ => cases h
      | nil =>
        simp only [checkAxis, Bool.and_eq_true] at h
        exact checkAxisAux_rows_nonneg margin rate bias 1 rows ([p0] :: ps) h.2
private theorem sumAxisRows_eq_range (rows : List (List Int)) (free : List Nat) (getC : Nat → Nat)
    (hlen : rows.length = free.length) :
    sumAxisRows rows (free.map getC) =
      sumFN (fun j => nthD (nthD rows j []) (getC (nthD free j 0)) 0) (List.range free.length) := by
  induction rows generalizing free with
  | nil => cases free with | nil => rfl | cons _ _ => cases hlen
  | cons r rs ih =>
    cases free with
    | nil => cases hlen
    | cons i is =>
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, sumAxisRows, List.length_cons]
      rw [List.range_succ_eq_map, sumFN_cons]
      have hmap : ∀ (l : List Nat),
          sumFN (fun j => nthD (nthD (r :: rs) j []) (getC (nthD (i :: is) j 0)) 0) (l.map (· + 1)) =
          sumFN (fun j => nthD (nthD rs j []) (getC (nthD is j 0)) 0) l := by
        intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
      rw [hmap, ← ih is (by omega)]; rfl
private theorem sumCoord_free_eq (free : List Nat) (getC : Nat → Nat) :
    sumFN (fun i => coord (getC i)) free =
      2 * (sumListNat (free.map getC) : Int) - (free.length : Int) * 8 := by
  induction free with
  | nil => simp [sumFN, sumListNat]
  | cons a as ih =>
    simp only [sumFN, coord, List.map_cons, sumListNat, List.length_cons]
    have hih : sumFN (fun i => 2 * (getC i : Int) - 8) as =
        2 * (sumListNat (as.map getC) : Int) - (as.length : Int) * 8 := ih
    omega
private def lookupPin (pins : List (Nat × Nat)) (i : Nat) : Option Nat :=
  match pins with
  | [] => none
  | (k, v) :: rest => if k == i then some v else lookupPin rest i
private theorem lookupPin_sound {pins : List (Nat × Nat)} {q : Nat → Nat}
    (ob : ObeysPins pins q) {i s : Nat} (h : lookupPin pins i = some s) : q i = s := by
  induction pins with
  | nil => cases h
  | cons p rest ih =>
    cases p with
    | mk k v =>
      simp only [lookupPin] at h
      split at h
      · have hk : k = i := beq_iff_eq.mp (by assumption)
        injection h with hv
        rw [← hk, ← hv]
        exact ob (k, v) (List.Mem.head _)
      · exact ih (fun p' hp' => ob p' (List.Mem.tail _ hp')) h
private def frozenSumCoord (pins : List (Nat × Nat)) (frozen : List Nat) (getC : Nat → Int) : Int :=
  match frozen with
  | [] => 0
  | i :: is =>
    match lookupPin pins i with
    | some s => getC s + frozenSumCoord pins is getC
    | none => 0
private def allPinned (pins : List (Nat × Nat)) (frozen : List Nat) : Bool :=
  frozen.all (fun i => (lookupPin pins i).isSome)
private theorem frozenSumCoord_eq {pins : List (Nat × Nat)} {q : Nat → Nat}
    (ob : ObeysPins pins q) (frozen : List Nat) (getC : Nat → Int)
    (hp : allPinned pins frozen = true) :
    frozenSumCoord pins frozen getC = sumFN (fun i => getC (q i)) frozen := by
  induction frozen with
  | nil => rfl
  | cons i is ih =>
    simp only [allPinned, List.all_cons, Bool.and_eq_true] at hp
    cases hl : lookupPin pins i with
    | none => simp [hl] at hp
    | some s =>
      simp only [frozenSumCoord, hl, sumFN, lookupPin_sound ob hl]
      rw [ih hp.2]
private def checkGroup (d : Nat) (free frozen : List Nat) : Bool :=
  decide (1 < 81 / d) &&
  decide (d ≤ 40) &&
  let u := free ++ frozen
  isNodupB u &&
  (u.length == (groupList d).length) &&
  u.all (fun i => decide (i < 81) && ((i + 1) % d == 0))
private theorem checkGroup_sound {d : Nat} {free frozen : List Nat}
    (h : checkGroup d free frozen = true) :
    1 < 81 / d ∧ d ≤ 40 ∧ free.Nodup ∧ frozen.Nodup ∧
    (∀ i, i ∈ free → i < 81) ∧
    (∀ i, i ∈ frozen → i < 81) ∧
    (∀ f : Nat → Int, sumFN f (groupList d) = sumFN f free + sumFN f frozen) := by
  simp only [checkGroup, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hmany, hd40⟩, ⟨hndB, hlen⟩, hall⟩
  have hnd : (free ++ frozen).Nodup := isNodupB_sound hndB
  have hflt : ∀ i, i ∈ free ++ frozen → i < 81 := by
    intro i hi
    have hm := all_mem hall hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1
  have hsub : ∀ i, i ∈ free ++ frozen → i ∈ groupList d := by
    intro i hi
    have hm := all_mem hall hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hm.1, beq_iff_eq.mpr hm.2⟩
  refine ⟨hmany, hd40, (List.nodup_append.mp hnd).1, (List.nodup_append.mp hnd).2.1,
    fun i hi => hflt i (List.mem_append_left _ hi),
    fun i hi => hflt i (List.mem_append_right _ hi), fun f => ?_⟩
  have heq : sumFN f (free ++ frozen) = sumFN f (groupList d) :=
    sumFN_nodup_subset_eq hnd (List.Pairwise.filter _ List.nodup_range) hlen hsub
  rw [← heq, sumFN_append]
private def lookupInt (tbl : List (Nat × Int)) (s : Nat) : Int :=
  match tbl with
  | [] => 0
  | (k, v) :: rest => if k == s then v else lookupInt rest s
private def allNonnegTbl (tbl : List (Nat × Int)) : Bool :=
  tbl.all (fun p => decide (0 ≤ p.2))
private theorem lookupInt_nonneg {tbl : List (Nat × Int)} (h : allNonnegTbl tbl = true) (s : Nat) :
    0 ≤ lookupInt tbl s := by
  induction tbl with
  | nil => exact Int.le_refl 0
  | cons p rest ih =>
    simp only [allNonnegTbl, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lookupInt
    split
    · exact h.1
    · exact ih h.2
private def checkPairs2 (rate Z0 Z1 margin : Int) (rA rB : List (Nat × Int)) : Bool :=
  rA.all fun (s, va) =>
    let sx := s / 9; let sy := s % 9
    rB.all fun (t, vb) =>
      if s == t then true else
      let dx : Int := 2 * ((sx + t / 9 : Nat) : Int) - 16 + Z0
      let dy : Int := 2 * ((sy + t % 9 : Nat) : Int) - 16 + Z1
      decide (va + vb ≤ margin + rate * (dx * dx + dy * dy))
private theorem checkPairs2_sound {rate Z0 Z1 margin : Int} {rA rB : List (Nat × Int)}
    (h : checkPairs2 rate Z0 Z1 margin rA rB = true)
    {s t : Nat} (hne : s ≠ t) (hs : s ∈ rA.map Prod.fst) (ht : t ∈ rB.map Prod.fst) :
    lookupInt rA s + lookupInt rB t ≤
      margin + rate *
        ((2 * ((s / 9 + t / 9 : Nat) : Int) - 16 + Z0) * (2 * ((s / 9 + t / 9 : Nat) : Int) - 16 + Z0) +
         (2 * ((s % 9 + t % 9 : Nat) : Int) - 16 + Z1) * (2 * ((s % 9 + t % 9 : Nat) : Int) - 16 + Z1)) := by
  have find_val : ∀ (tbl : List (Nat × Int)) (k : Nat), k ∈ tbl.map Prod.fst → (k, lookupInt tbl k) ∈ tbl := by
    intro tbl k hk
    induction tbl with
    | nil => cases hk
    | cons p rest ih =>
      cases p with
      | mk k0 v0 =>
        unfold lookupInt
        by_cases heq : k0 = k
        · simp [heq]
        · have hne' : (k0 == k) = false := beq_false_of_ne heq
          simp only [hne']
          simp only [List.map_cons, List.mem_cons] at hk
          rcases hk with rfl | hrest
          · exact absurd rfl heq
          · exact List.Mem.tail _ (ih hrest)
  have h1 := all_mem h (find_val rA s hs)
  have h2 := all_mem h1 (find_val rB t ht)
  have hneb : (s == t) = false := beq_false_of_ne hne
  simpa [hneb] using h2
private def check3AB (rA rB : List (Nat × Int)) (potAB : List (List Int)) : Bool :=
  rA.all fun (s, va) =>
    let sx := s / 9; let sy := s % 9
    rB.all fun (t, vb) =>
      if s == t then true else
      let pv := nthD (nthD potAB (sx + t / 9) []) (sy + t % 9) (-1)
      decide (0 ≤ pv) && decide (va + vb ≤ pv)
private def check3C (rate Z0 Z1 margin : Int) (potAB : List (List Int)) (rC : List (Nat × Int)) : Bool :=
  let rec goRows (px : Nat) : List (List Int) → Bool
    | [] => true
    | row :: rows =>
      let rec goCols (py : Nat) : List Int → Bool
        | [] => true
        | pv :: pvs =>
          let ok := if decide (pv < 0) then true else
            rC.all fun (u, vc) =>
              let dx : Int := 2 * ((px + u / 9 : Nat) : Int) - 24 + Z0
              let dy : Int := 2 * ((py + u % 9 : Nat) : Int) - 24 + Z1
              decide (pv + vc ≤ margin + rate * (dx * dx + dy * dy))
          ok && goCols (py + 1) pvs
      goCols 0 row && goRows (px + 1) rows
  goRows 0 potAB
private theorem find_lookupInt_mem : ∀ (tbl : List (Nat × Int)) (k : Nat),
    k ∈ tbl.map Prod.fst → (k, lookupInt tbl k) ∈ tbl := by
  intro tbl k hk
  induction tbl with
  | nil => cases hk
  | cons p rest ih =>
    cases p with
    | mk k0 v0 =>
      unfold lookupInt
      by_cases heq : k0 = k
      · simp [heq]
      · simp only [beq_false_of_ne heq]
        simp only [List.map_cons, List.mem_cons] at hk
        rcases hk with rfl | hrest
        · exact absurd rfl heq
        · exact List.Mem.tail _ (ih hrest)
private def check3Cols (rate Z0 Z1 margin : Int) (rC : List (Nat × Int)) (px py : Nat) : List Int → Bool
  | [] => true
  | pv :: pvs =>
    let ok := if pv < 0 then true else
      rC.all fun (u, vc) =>
        let dx : Int := 2 * ((px + u / 9 : Nat) : Int) - 24 + Z0
        let dy : Int := 2 * ((py + u % 9 : Nat) : Int) - 24 + Z1
        decide (pv + vc ≤ margin + rate * (dx * dx + dy * dy))
    ok && check3Cols rate Z0 Z1 margin rC px (py + 1) pvs
private def check3Rows (rate Z0 Z1 margin : Int) (rC : List (Nat × Int)) (px : Nat) : List (List Int) → Bool
  | [] => true
  | row :: rows =>
    check3Cols rate Z0 Z1 margin rC px 0 row &&
    check3Rows rate Z0 Z1 margin rC (px + 1) rows
private theorem check3Cols_sound {rate Z0 Z1 margin : Int} {rC : List (Nat × Int)}
    {px py0 : Nat} {row : List Int}
    (h : check3Cols rate Z0 Z1 margin rC px py0 row = true)
    {py : Nat} (hpy : py < row.length) (hpv : 0 ≤ nthD row py (-1))
    {u : Nat} (hu : u ∈ rC.map Prod.fst) :
    nthD row py (-1) + lookupInt rC u ≤ margin + rate *
      ((2 * ((px + u / 9 : Nat) : Int) - 24 + Z0) * (2 * ((px + u / 9 : Nat) : Int) - 24 + Z0) +
       (2 * ((py0 + py + u % 9 : Nat) : Int) - 24 + Z1) * (2 * ((py0 + py + u % 9 : Nat) : Int) - 24 + Z1)) := by
  induction row generalizing py0 py with
  | nil => cases hpy
  | cons pv pvs ih =>
    simp only [check3Cols, Bool.and_eq_true] at h
    cases py with
    | zero =>
      simp only [nthD] at hpv ⊢
      have hnot : ¬ (pv < 0) := by omega
      rw [if_neg hnot] at h
      have hmem := all_mem h.1 (find_lookupInt_mem rC u hu)
      simpa [Nat.add_zero] using hmem
    | succ k =>
      have hk := ih h.2 (Nat.lt_of_succ_lt_succ hpy) hpv
      have heq : py0 + 1 + k = py0 + (k + 1) := by omega
      rw [heq] at hk; exact hk
private theorem check3Rows_sound {rate Z0 Z1 margin : Int} {rC : List (Nat × Int)}
    {px0 : Nat} {potAB : List (List Int)}
    (h : check3Rows rate Z0 Z1 margin rC px0 potAB = true)
    {px py : Nat} (hpx : px < potAB.length) (hpy : py < (nthD potAB px []).length)
    (hpv : 0 ≤ nthD (nthD potAB px []) py (-1))
    {u : Nat} (hu : u ∈ rC.map Prod.fst) :
    nthD (nthD potAB px []) py (-1) + lookupInt rC u ≤ margin + rate *
      ((2 * ((px0 + px + u / 9 : Nat) : Int) - 24 + Z0) * (2 * ((px0 + px + u / 9 : Nat) : Int) - 24 + Z0) +
       (2 * ((py + u % 9 : Nat) : Int) - 24 + Z1) * (2 * ((py + u % 9 : Nat) : Int) - 24 + Z1)) := by
  induction potAB generalizing px0 px with
  | nil => cases hpx
  | cons row rows ih =>
    simp only [check3Rows, Bool.and_eq_true] at h
    cases px with
    | zero =>
      simp only [nthD] at hpv ⊢
      have hk := check3Cols_sound h.1 hpy hpv hu
      simpa [Nat.add_zero] using hk
    | succ k =>
      have hk := ih h.2 (Nat.lt_of_succ_lt_succ hpx) hpy hpv
      have heq : px0 + 1 + k = px0 + (k + 1) := by omega
      rw [heq] at hk; exact hk
private inductive BandAny where
  | b0 (d : Nat) (rate Z0 Z1 : Int) (frozen : List Nat)
  | b1 (d : Nat) (rate bX bY : Int) (free frozen : List Nat)
       (rX rY pX pY : List (List Int)) (mX mY : Int)
  | b2 (d : Nat) (rate Z0 Z1 margin : Int) (a b : Nat) (frozen : List Nat)
       (rA rB : List (Nat × Int))
  | b3 (d : Nat) (rate Z0 Z1 margin : Int) (a b c : Nat) (frozen : List Nat)
       (rA rB rC : List (Nat × Int)) (potAB : List (List Int))
private def BandAny.d : BandAny → Nat
  | .b0 d _ _ _ _ => d
  | .b1 d _ _ _ _ _ _ _ _ _ _ _ => d
  | .b2 d _ _ _ _ _ _ _ _ _ => d
  | .b3 d _ _ _ _ _ _ _ _ _ _ _ _ => d
private def BandAny.margin : BandAny → Int
  | .b0 _ rate Z0 Z1 _ => -rate * (Z0 * Z0 + Z1 * Z1)
  | .b1 _ _ _ _ _ _ _ _ _ _ mX mY => mX + mY
  | .b2 _ _ _ _ m _ _ _ _ _ => m
  | .b3 _ _ _ _ m _ _ _ _ _ _ _ _ => m
private def BandAny.freeLabels : BandAny → List Nat
  | .b0 _ _ _ _ _ => []
  | .b1 _ _ _ _ free _ _ _ _ _ _ _ => free
  | .b2 _ _ _ _ _ a b _ _ _ => [a, b]
  | .b3 _ _ _ _ _ a b c _ _ _ _ _ => [a, b, c]
private def BandAny.grant (band : BandAny) (i s : Nat) : Int :=
  match band with
  | .b0 _ _ _ _ _ => 0
  | .b1 _ _ _ _ free _ rX rY _ _ _ _ =>
    let rec go (f : List Nat) (xs ys : List (List Int)) : Int :=
      match f, xs, ys with
      | k :: ks, rx :: rxs, ry :: rys =>
        if k == i then nthD rx (s / 9) 0 + nthD ry (s % 9) 0 else go ks rxs rys
      | _, _, _ => 0
    go free rX rY
  | .b2 _ _ _ _ _ a b _ rA rB =>
    (if i == a then lookupInt rA s else 0) + (if i == b then lookupInt rB s else 0)
  | .b3 _ _ _ _ _ a b c _ rA rB rC _ =>
    (if i == a then lookupInt rA s else 0) +
    (if i == b then lookupInt rB s else 0) +
    (if i == c then lookupInt rC s else 0)
private def checkDomCovers (domL : List (List Nat)) (i : Nat) (tbl : List (Nat × Int)) : Bool :=
  (nthD domL i []).all (fun s => (tbl.map Prod.fst).contains s)
private theorem checkDomCovers_sound {domL : List (List Nat)} {i : Nat} {tbl : List (Nat × Int)}
    (h : checkDomCovers domL i tbl = true) {s : Nat} (hs : s ∈ nthD domL i []) :
    s ∈ tbl.map Prod.fst :=
  (contains_eq_true_iff _ _).mp (all_mem h hs)
private def BandAny.verify (pins : List (Nat × Nat)) (domL : List (List Nat)) (scale : Int) : BandAny → Bool
  | .b0 d rate Z0 Z1 frozen =>
    (rate == scale * nthD phi9 d 0) &&
    checkGroup d [] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord (s / 9))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord (s % 9)))
  | .b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    (rate == scale * nthD phi9 d 0) &&
    checkGroup d free frozen &&
    allPinned pins frozen &&
    (bX == frozenSumCoord pins frozen (fun s => coord (s / 9)) - (free.length : Int) * 8) &&
    (bY == frozenSumCoord pins frozen (fun s => coord (s % 9)) - (free.length : Int) * 8) &&
    (rX.length == free.length) && (rY.length == free.length) &&
    checkAxis mX rate bX rX pX && checkAxis mY rate bY rY pY
  | .b2 d rate Z0 Z1 margin a b frozen rA rB =>
    (rate == scale * nthD phi9 d 0) &&
    checkGroup d [a, b] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord (s / 9))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord (s % 9))) &&
    allNonnegTbl rA && allNonnegTbl rB &&
    checkDomCovers domL a rA && checkDomCovers domL b rB &&
    checkPairs2 rate Z0 Z1 margin rA rB
  | .b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    (rate == scale * nthD phi9 d 0) &&
    checkGroup d [a, b, c] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord (s / 9))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord (s % 9))) &&
    allNonnegTbl rA && allNonnegTbl rB && allNonnegTbl rC &&
    checkDomCovers domL a rA && checkDomCovers domL b rB && checkDomCovers domL c rC &&
    (potAB.length == 17) && potAB.all (fun row => row.length == 17) &&
    check3AB rA rB potAB && check3Rows rate Z0 Z1 margin rC 0 potAB

private def grant1Go (i s : Nat) : List Nat → List (List Int) → List (List Int) → Int
  | k :: ks, rx :: rxs, ry :: rys =>
    if k == i then nthD rx (s / 9) 0 + nthD ry (s % 9) 0 else grant1Go i s ks rxs rys
  | _, _, _ => 0
private theorem BandAny_grant_b1_eq (d : Nat) (rate bX bY : Int) (free frozen : List Nat)
    (rX rY pX pY : List (List Int)) (mX mY : Int) (i s : Nat) :
    (BandAny.b1 d rate bX bY free frozen rX rY pX pY mX mY).grant i s =
    grant1Go i s free rX rY := by
  unfold BandAny.grant
  dsimp only
  induction free generalizing rX rY with
  | nil => rfl
  | cons k ks ih =>
    cases rX with
    | nil => rfl
    | cons rx rxs =>
      cases rY with
      | nil => rfl
      | cons ry rys =>
        unfold BandAny.grant.go grant1Go
        split
        · rfl
        · exact ih rxs rys
private theorem grant1Go_nonneg {i s : Nat} {free : List Nat} {rX rY : List (List Int)}
    (hx : ∀ j y, 0 ≤ nthD (nthD rX j []) y 0)
    (hy : ∀ j y, 0 ≤ nthD (nthD rY j []) y 0) :
    0 ≤ grant1Go i s free rX rY := by
  induction free generalizing rX rY with
  | nil => exact Int.le_refl 0
  | cons k ks ih =>
    cases rX with
    | nil => exact Int.le_refl 0
    | cons rx rxs =>
      cases rY with
      | nil => exact Int.le_refl 0
      | cons ry rys =>
        simp only [grant1Go]
        split
        · have h1 := hx 0 (s / 9)
          have h2 := hy 0 (s % 9)
          simp only [nthD] at h1 h2
          omega
        · exact ih (fun j y => hx (j + 1) y) (fun j y => hy (j + 1) y)
private theorem sumFN_grant1Go (q : Nat → Nat) (free : List Nat) (rX rY : List (List Int))
    (hnd : free.Nodup) (hflt : ∀ i, i ∈ free → i < 81)
    (hrxL : rX.length = free.length) (hryL : rY.length = free.length) :
    sumFN (fun i => grant1Go i (q i) free rX rY) (List.range 81) =
      sumAxisRows rX (free.map (fun i => q i / 9)) +
      sumAxisRows rY (free.map (fun i => q i % 9)) := by
  have hmem_zero : ∀ i, i ∉ free → grant1Go i (q i) free rX rY = 0 := by
    intro i hi
    induction free generalizing rX rY with
    | nil => rfl
    | cons k ks ih =>
      cases rX with
      | nil => cases hrxL
      | cons rx rxs =>
        cases rY with
        | nil => cases hryL
        | cons ry rys =>
          simp only [List.mem_cons, not_or] at hi
          simp only [grant1Go, beq_false_of_ne (Ne.symm hi.1)]
          exact ih rxs rys (List.nodup_cons.mp hnd).2
            (fun x hx => hflt x (List.Mem.tail _ hx))
            (by simp at hrxL; exact hrxL) (by simp at hryL; exact hryL) hi.2
  have hsub_eq : sumFN (fun i => grant1Go i (q i) free rX rY) (List.range 81) =
      sumFN (fun i => grant1Go i (q i) free rX rY) free := by
    let g (i : Nat) := grant1Go i (q i) free rX rY
    have hsplit : ∀ (xs : List Nat),
        sumFN g xs = sumFN g (xs.filter (fun i => free.contains i)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [sumFN, List.filter_cons]
        cases ha : free.contains a with
        | true =>
          simp only [↓reduceIte, sumFN, ih]
        | false =>
          have hnot : a ∉ free := fun hm => by
            rw [(contains_eq_true_iff free a).mpr hm] at ha; cases ha
          simp only [ Bool.false_eq_true, ↓reduceIte, ih, g, hmem_zero a hnot, Int.zero_add]
    rw [hsplit (List.range 81)]
    apply sumFN_eq_of_nodup_same (List.Pairwise.filter _ List.nodup_range) hnd
    intro a
    constructor
    · intro ha
      have hf := (List.mem_filter.mp ha).2
      exact (contains_eq_true_iff free a).mp hf
    · intro ha
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hflt a ha),
        (contains_eq_true_iff free a).mpr ha⟩
  rw [hsub_eq]
  clear hmem_zero hsub_eq
  induction free generalizing rX rY with
  | nil =>
    cases rX with
    | nil => cases rY with | nil => rfl | cons _ _ => cases hryL
    | cons _ _ => cases hrxL
  | cons k ks ih =>
    cases rX with
    | nil => cases hrxL
    | cons rx rxs =>
      cases rY with
      | nil => cases hryL
      | cons ry rys =>
        have hk_not : k ∉ ks := (List.nodup_cons.mp hnd).1
        have hnd_ks : ks.Nodup := (List.nodup_cons.mp hnd).2
        simp only [sumFN, grant1Go, beq_self_eq_true, ↓reduceIte, List.map_cons, sumAxisRows]
        have htail : sumFN (fun i => if k == i then nthD rx (q i / 9) 0 + nthD ry (q i % 9) 0
            else grant1Go i (q i) ks rxs rys) ks =
          sumFN (fun i => grant1Go i (q i) ks rxs rys) ks := by
          apply sumFN_congr
          intro i hi
          have hne : k ≠ i := fun heq => hk_not (heq ▸ hi)
          simp [beq_false_of_ne hne]
        rw [htail, ih rxs rys hnd_ks (fun x hx => hflt x (List.Mem.tail _ hx))
          (by simp at hrxL; exact hrxL) (by simp at hryL; exact hryL)]
        omega
private theorem sumFN_ite_eq {m : Nat} (k : Nat) (hk : k < m) (f : Nat → Int) :
    sumFN (fun i => if i == k then f i else 0) (List.range m) = f k := by
  have hsplit : ∀ (xs : List Nat), xs.Nodup →
      sumFN (fun i => if i == k then f i else 0) xs = if k ∈ xs then f k else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp [sumFN]
    | cons a as ih =>
      have ha := List.nodup_cons.mp hnd
      simp only [sumFN, ih ha.2]
      by_cases heq : a = k
      · subst heq
        have hnot : a ∉ as := ha.1
        simp [hnot]
      · have hneb : (a == k) = false := beq_false_of_ne heq
        simp [hneb]
        by_cases hmem : k ∈ as
        · simp [hmem]
        · have hne' : k ≠ a := Ne.symm heq
          simp [hmem, hne']
  rw [hsplit (List.range m) List.nodup_range, if_pos (List.mem_range.mpr hk)]
private theorem BandAny_grant_nonneg {pins : List (Nat × Nat)} {domL : List (List Nat)} {scale : Int}
    {band : BandAny} (hv : band.verify pins domL scale = true) (i s : Nat) :
    0 ≤ band.grant i s := by
  cases band with
  | b0 _ _ _ _ _ => exact Int.le_refl 0
  | b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    rw [BandAny_grant_b1_eq]
    simp only [BandAny.verify, Bool.and_eq_true] at hv
    exact grant1Go_nonneg (checkAxis_rows_nonneg hv.1.2) (checkAxis_rows_nonneg hv.2)
  | b2 d rate Z0 Z1 margin a b frozen rA rB =>
    simp only [BandAny.verify, Bool.and_eq_true] at hv
    have hA := lookupInt_nonneg hv.1.1.1.1.2 s
    have hB := lookupInt_nonneg hv.1.1.1.2 s
    simp only [BandAny.grant]
    split <;> split <;> omega
  | b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    simp only [BandAny.verify, Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hnnA⟩, hnnB⟩, hnnC⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have hA := lookupInt_nonneg hnnA s
    have hB := lookupInt_nonneg hnnB s
    have hC := lookupInt_nonneg hnnC s
    simp only [BandAny.grant]
    split <;> split <;> split <;> omega
private theorem BandAny_verify_sound {pins : List (Nat × Nat)} {domL : List (List Nat)} {scale : Int}
    {band : BandAny} (hv : band.verify pins domL scale = true)
    (q : Bij81) (ob : ObeysPins pins q.f)
    (hdom : ∀ i, i < 81 → q.f i ∈ nthD domL i []) :
    band.d ≤ 40 ∧
    sumFN (fun i => band.grant i (q.f i)) (List.range 81) ≤
      band.margin + scale * penalty9 q.f band.d := by
  cases band with
  | b0 d rate Z0 Z1 frozen =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩
    obtain ⟨hmany, hd40, _, _, _, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hfx : sumFN (fun i => coord (q.f i / 9)) (groupList d) = Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 9)) = sumFN (fun i => coord (q.f i / 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 9)) hpin
      rw [hgrpSum, sumFN, ← hfz, hZ0]; omega
    have hfy : sumFN (fun i => coord (q.f i % 9)) (groupList d) = Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 9)) = sumFN (fun i => coord (q.f i % 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 9)) hpin
      rw [hgrpSum, sumFN, ← hfz, hZ1]; omega
    refine ⟨hd40, ?_⟩
    simp only [BandAny.grant, sumFN_zero, BandAny.margin, BandAny.d, penalty9, if_pos hmany, hfx, hfy]
    rw [hrate, Int.neg_mul, ← Int.mul_assoc]
    omega
  | b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hbX⟩, hbY⟩, hrxL⟩, hryL⟩, haxX⟩, haxY⟩
    obtain ⟨hmany, hd40, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hbx := checkAxis_bound haxX (free.map (fun i => q.f i / 9))
      (by simp [hrxL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
          have := q.flt i (hflt i hi); omega)
    have hby := checkAxis_bound haxY (free.map (fun i => q.f i % 9))
      (by simp [hryL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
          exact Nat.mod_lt _ (by decide))
    have hsumX : sumFN (fun i => coord (q.f i / 9)) (groupList d) =
        bX + 2 * (sumListNat (free.map (fun i => q.f i / 9)) : Int) := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 9)) = sumFN (fun i => coord (q.f i / 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 9)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbX]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 9)) (groupList d) =
        bY + 2 * (sumListNat (free.map (fun i => q.f i % 9)) : Int) := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 9)) = sumFN (fun i => coord (q.f i % 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 9)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbY]; omega
    refine ⟨hd40, ?_⟩
    rw [sumFN_congr (g := fun i => grant1Go i (q.f i) free rX rY) (fun i _ => BandAny_grant_b1_eq ..)]
    rw [sumFN_grant1Go q.f free rX rY hnd hflt hrxL hryL]
    simp only [BandAny.margin, BandAny.d, penalty9, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hbx hby
    rw [Int.mul_add, Int.mul_add]
    omega
  | b2 d rate Z0 Z1 margin a b frozen rA rB =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩, _⟩, _⟩, hcovA⟩, hcovB⟩, hpairs⟩
    obtain ⟨hmany, hd40, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have ha_lt : a < 81 := hflt a (List.Mem.head _)
    have hb_lt : b < 81 := hflt b (List.Mem.tail _ (List.Mem.head _))
    have hab : a ≠ b := fun heq => by
      have := (List.nodup_cons.mp hnd).1; exact this (heq ▸ List.Mem.head _)
    have hqne : q.f a ≠ q.f b := fun heq => hab (by
      have := congrArg q.inv heq; rwa [q.li a ha_lt, q.li b hb_lt] at this)
    have hAs := checkDomCovers_sound hcovA (hdom a ha_lt)
    have hBt := checkDomCovers_sound hcovB (hdom b hb_lt)
    have hle := checkPairs2_sound hpairs hqne hAs hBt
    have hsumX : sumFN (fun i => coord (q.f i / 9)) (groupList d) =
        2 * ((q.f a / 9 + q.f b / 9 : Nat) : Int) - 16 + Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 9)) = sumFN (fun i => coord (q.f i / 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 9)) hpin
      rw [hgrpSum, ← hfz, hZ0]
      simp only [sumFN, coord, Int.natCast_add]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 9)) (groupList d) =
        2 * ((q.f a % 9 + q.f b % 9 : Nat) : Int) - 16 + Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 9)) = sumFN (fun i => coord (q.f i % 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 9)) hpin
      rw [hgrpSum, ← hfz, hZ1]
      simp only [sumFN, coord, Int.natCast_add]; omega
    refine ⟨hd40, ?_⟩
    simp only [BandAny.grant, sumFN_add, sumFN_ite_eq a ha_lt, sumFN_ite_eq b hb_lt,
      BandAny.margin, BandAny.d, penalty9, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hle
    omega
  | b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩, _⟩, _⟩, _⟩, hcovA⟩, hcovB⟩, hcovC⟩, hpL⟩, hrowL⟩, h3ab⟩, h3c⟩
    obtain ⟨hmany, hd40, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have ha_lt : a < 81 := hflt a (List.Mem.head _)
    have hb_lt : b < 81 := hflt b (List.Mem.tail _ (List.Mem.head _))
    have hc_lt : c < 81 := hflt c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hab : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.Mem.head _)
    have hqne : q.f a ≠ q.f b := fun heq => hab (by
      have := congrArg q.inv heq; rwa [q.li a ha_lt, q.li b hb_lt] at this)
    have hAs := checkDomCovers_sound hcovA (hdom a ha_lt)
    have hBt := checkDomCovers_sound hcovB (hdom b hb_lt)
    have hCu := checkDomCovers_sound hcovC (hdom c hc_lt)
    unfold check3AB at h3ab
    have h3ab1 := all_mem h3ab (find_lookupInt_mem rA (q.f a) hAs)
    dsimp only at h3ab1
    have hpair_mem := all_mem h3ab1 (find_lookupInt_mem rB (q.f b) hBt)
    have hneb : (q.f a == q.f b) = false := beq_false_of_ne hqne
    dsimp only at hpair_mem
    rw [hneb] at hpair_mem
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair_mem
    let px := q.f a / 9 + q.f b / 9
    let py := q.f a % 9 + q.f b % 9
    have hqa := q.flt a ha_lt; have hqb := q.flt b hb_lt
    have hpx_lt : px < potAB.length := by omega
    have hrow_b : ((nthD potAB px []).length == 17) = true :=
      all_mem (p := fun row => row.length == 17) hrowL (mem_nthD potAB px [] hpx_lt)
    have hrow_len : (nthD potAB px []).length = 17 := beq_iff_eq.mp hrow_b
    have hpy_lt : py < (nthD potAB px []).length := by rw [hrow_len]; omega
    have hpu := check3Rows_sound h3c hpx_lt hpy_lt hpair_mem.1 hCu
    simp only [Nat.zero_add] at hpu
    have hsumX : sumFN (fun i => coord (q.f i / 9)) (groupList d) =
        2 * ((px + q.f c / 9 : Nat) : Int) - 24 + Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 9)) = sumFN (fun i => coord (q.f i / 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 9)) hpin
      rw [hgrpSum, ← hfz, hZ0]
      simp only [sumFN, coord, px, Int.natCast_add]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 9)) (groupList d) =
        2 * ((py + q.f c % 9 : Nat) : Int) - 24 + Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 9)) = sumFN (fun i => coord (q.f i % 9)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 9)) hpin
      rw [hgrpSum, ← hfz, hZ1]
      simp only [sumFN, coord, py, Int.natCast_add]; omega
    refine ⟨hd40, ?_⟩
    simp only [BandAny.grant, sumFN_add, sumFN_ite_eq a ha_lt, sumFN_ite_eq b hb_lt,
      sumFN_ite_eq c hc_lt, BandAny.margin, BandAny.d, penalty9, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hpu
    dsimp only [px, py] at hpu hpair_mem ⊢
    omega
private structure Band1 where
  d : Nat
  rate : Int
  bX : Int
  bY : Int
  free : List Nat
  frozen : List Nat
  rX : List (List Int)
  rY : List (List Int)
  pX : List (List Int)
  pY : List (List Int)
  mX : Int
  mY : Int
private def Band1.grantAt (b : Band1) (j s : Nat) : Int :=
  nthD (nthD b.rX j []) (s / 9) 0 + nthD (nthD b.rY j []) (s % 9) 0
private def Band1.sumGrants (b : Band1) (q : Nat → Nat) : Int :=
  sumFN (fun j => b.grantAt j (q (nthD b.free j 0))) (List.range b.free.length)
private def Band1.verify (b : Band1) (pins : List (Nat × Nat)) (scale : Int) : Bool :=
  (b.rate == scale * nthD phi9 b.d 0) &&
  checkGroup b.d b.free b.frozen &&
  allPinned pins b.frozen &&
  (b.bX == frozenSumCoord pins b.frozen (fun s => coord (s / 9)) - (b.free.length : Int) * 8) &&
  (b.bY == frozenSumCoord pins b.frozen (fun s => coord (s % 9)) - (b.free.length : Int) * 8) &&
  (b.rX.length == b.free.length) && (b.rY.length == b.free.length) &&
  checkAxis b.mX b.rate b.bX b.rX b.pX && checkAxis b.mY b.rate b.bY b.rY b.pY
private def addList9 : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addList9 xs ys
  | _, _ => []
private def zeroList9 : List Int := [0,0,0,0,0,0,0,0,0]
private theorem nthD_zeroList9 (k : Nat) : nthD zeroList9 k 0 = 0 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _ + 9 => rfl
private theorem nthD_addList9 (xs ys : List Int) (hx : xs.length = 9) (hy : ys.length = 9) (k : Nat) :
    nthD (addList9 xs ys) k 0 = nthD xs k 0 + nthD ys k 0 := by
  have go : ∀ (a b : List Int), a.length = b.length → ∀ j,
      nthD (addList9 a b) j 0 = nthD a j 0 + nthD b j 0 := by
    intro a b hab j
    induction a generalizing b j with
    | nil =>
      cases b with | nil => cases j <;> simp [addList9, nthD] | cons _ _ => cases hab
    | cons u us ih =>
      cases b with
      | nil => cases hab
      | cons v vs =>
        cases j with
        | zero => rfl
        | succ m => exact ih vs (by simp at hab; exact hab) m
  exact go xs ys (by omega) k
private def menuFeeXY (bands : List Band1) (menu : List (Nat × Nat)) : List Int × List Int :=
  match menu with
  | [] => (zeroList9, zeroList9)
  | (bid, slot) :: rest =>
    let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
    let (rx, ry) := menuFeeXY bands rest
    (addList9 (nthD b.rX slot zeroList9) rx, addList9 (nthD b.rY slot zeroList9) ry)
private def menuFeeAt (bands : List Band1) (menu : List (Nat × Nat)) (s : Nat) : Int :=
  match menu with
  | [] => 0
  | (bid, slot) :: rest =>
    let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
    b.grantAt slot s + menuFeeAt bands rest s
private theorem menuFeeXY_len (bands : List Band1) (menu : List (Nat × Nat))
    (hrx : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 9)
    (hry : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 9)
    (hmb : ∀ p, p ∈ menu → p.1 < bands.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rX.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rY.length) :
    (menuFeeXY bands menu).1.length = 9 ∧ (menuFeeXY bands menu).2.length = 9 := by
  induction menu with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    cases p with
    | mk bid slot =>
      have hp := hmb (bid, slot) (List.Mem.head _)
      let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
      have hb_mem : b ∈ bands := mem_nthD bands bid _ hp.1
      have hrlX : (nthD b.rX slot zeroList9).length = 9 := hrx b hb_mem _ (mem_nthD b.rX slot zeroList9 hp.2.1)
      have hrlY : (nthD b.rY slot zeroList9).length = 9 := hry b hb_mem _ (mem_nthD b.rY slot zeroList9 hp.2.2)
      have hrest := ih (fun x hx => hmb x (List.Mem.tail _ hx))
      have hlen_add : ∀ (u v : List Int), u.length = 9 → v.length = 9 → (addList9 u v).length = 9 := by
        intro u v hu hv
        match u, v, hu, hv with
        | [_,_,_,_,_,_,_,_,_], [_,_,_,_,_,_,_,_,_], rfl, rfl => rfl
      simp only [menuFeeXY]
      exact ⟨hlen_add _ _ hrlX hrest.1, hlen_add _ _ hrlY hrest.2⟩
private theorem menuFeeXY_eq (bands : List Band1) (menu : List (Nat × Nat))
    (hrx : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 9)
    (hry : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 9)
    (hmb : ∀ p, p ∈ menu → p.1 < bands.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rX.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rY.length)
    (s : Nat) :
    nthD (menuFeeXY bands menu).1 (s / 9) 0 + nthD (menuFeeXY bands menu).2 (s % 9) 0 =
    menuFeeAt bands menu s := by
  induction menu with
  | nil => simp [menuFeeXY, menuFeeAt, nthD_zeroList9]
  | cons p rest ih =>
    cases p with
    | mk bid slot =>
      have hp := hmb (bid, slot) (List.Mem.head _)
      let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
      have hb_mem : b ∈ bands := mem_nthD bands bid _ hp.1
      have hrlX : (nthD b.rX slot zeroList9).length = 9 := hrx b hb_mem _ (mem_nthD b.rX slot zeroList9 hp.2.1)
      have hrlY : (nthD b.rY slot zeroList9).length = 9 := hry b hb_mem _ (mem_nthD b.rY slot zeroList9 hp.2.2)
      have hrestL := menuFeeXY_len bands rest hrx hry (fun x hx => hmb x (List.Mem.tail _ hx))
      have hrestEq := ih (fun x hx => hmb x (List.Mem.tail _ hx))
      have hnth_dflt : ∀ (rs : List (List Int)) (sl : Nat), sl < rs.length →
          nthD rs sl zeroList9 = nthD rs sl [] := by
        intro rs sl hsl
        induction rs generalizing sl with
        | nil => cases hsl
        | cons r rs ihr =>
          cases sl with | zero => rfl | succ m => exact ihr m (Nat.lt_of_succ_lt_succ hsl)
      simp only [menuFeeXY, menuFeeAt, Band1.grantAt]
      cases hm : menuFeeXY bands rest with
      | mk rx ry =>
        rw [hm] at hrestL hrestEq
        dsimp only at hrestL hrestEq ⊢
        dsimp only [b] at hrlX hrlY ⊢
        rw [nthD_addList9 _ _ hrlX hrestL.1, nthD_addList9 _ _ hrlY hrestL.2,
            hnth_dflt _ slot hp.2.1, hnth_dflt _ slot hp.2.2]
        dsimp only
        omega
private def take9 {α : Type} : List α → List α × List α
  | a0::a1::a2::a3::a4::a5::a6::a7::a8::rest => ([a0,a1,a2,a3,a4,a5,a6,a7,a8], rest)
  | xs => (xs, [])
private def check9ColsR (scale w : Int) (gap : Int) (forbMask domMask : Nat) (s0 : Nat)
    (rfx : Int) (rx2 : Int) : List Int → List Int → List Bool → List Int → Bool
  | [], [], [], [] => true
  | fy :: fys, col :: cols, fr :: frs, cy2 :: cy2s =>
    let ok := if fr && !(forbMask.testBit s0) then
      let sl := rfx + col + fy - scale * (w * (rx2 + cy2))
      decide (0 ≤ sl) && (decide (gap < sl) || domMask.testBit s0)
    else true
    ok && check9ColsR scale w gap forbMask domMask (s0 + 1) rfx rx2 fys cols frs cy2s
  | _, _, _, _ => false
private def cy2List : List Int := [64, 36, 16, 4, 0, 4, 16, 36, 64]
private theorem cy2List_eq (c : Nat) (hc : c < 9) : nthD cy2List c 0 = coord c * coord c := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
private theorem check9ColsR_sound {scale w gap : Int} {forbMask domMask s0 : Nat} {rfx rx2 : Int}
    {fys cols : List Int} {frs : List Bool} {cy2s : List Int}
    (h : check9ColsR scale w gap forbMask domMask s0 rfx rx2 fys cols frs cy2s = true)
    {c : Nat} (hc : c < fys.length)
    (hfr : nthD frs c false = true) (hfb : forbMask.testBit (s0 + c) = false) :
    let sl := rfx + nthD cols c 0 + nthD fys c 0 - scale * (w * (rx2 + nthD cy2s c 0))
    0 ≤ sl ∧ (sl ≤ gap → domMask.testBit (s0 + c) = true) := by
  induction fys generalizing cols frs cy2s s0 c with
  | nil => cases hc
  | cons fy fys ih =>
    cases cols with
    | nil => simp [check9ColsR] at h
    | cons col cols =>
      cases frs with
      | nil => simp [check9ColsR] at h
      | cons fr frs =>
        cases cy2s with
        | nil => simp [check9ColsR] at h
        | cons cy2 cy2s =>
          unfold check9ColsR at h
          rw [Bool.and_eq_true] at h
          cases c with
          | zero =>
            simp only [nthD, Nat.add_zero] at hfr hfb ⊢
            have h1 := h.1
            rw [hfr, hfb] at h1
            simp only [Bool.not_false, Bool.and_self, ↓reduceIte,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
            exact ⟨h1.1, fun hle => by
              rcases h1.2 with hgt | htb
              · omega
              · exact htb⟩
          | succ k =>
            have heq : s0 + 1 + k = s0 + (k + 1) := by omega
            have hk := ih h.2 (Nat.lt_of_succ_lt_succ hc) hfr (by rwa [heq])
            rwa [heq] at hk
private def check9RowsR (scale w row gap : Int) (forbMask domMask : Nat) (r0 : Nat)
    (fx fy : List Int) (cols : List Int) (frees : List Bool) : Bool :=
  match fx with
  | [] => true
  | fxr :: fxrs =>
    let (c9, crest) := take9 cols
    let (f9, frest) := take9 frees
    let rx := coord r0
    check9ColsR scale w gap forbMask domMask (9 * r0) (row + fxr) (rx * rx) fy c9 f9 cy2List &&
    check9RowsR scale w row gap forbMask domMask (r0 + 1) fxrs fy crest frest
private theorem take9_nthD {α : Type} (xs : List α) (dflt : α) (c : Nat) (hc : c < 9) :
    nthD (take9 xs).1 c dflt = nthD xs c dflt ∧
    ∀ k, nthD (take9 xs).2 k dflt = nthD xs (9 + k) dflt := by
  match xs with
  | a0::a1::a2::a3::a4::a5::a6::a7::a8::rest =>
    refine ⟨?_, fun k => ?_⟩
    · match c, hc with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    · have : 9 + k = k + 9 := by omega
      rw [this]; rfl
  | [] => exact ⟨rfl, fun _ => rfl⟩
  | [a0] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                    rw [h]; rfl⟩
  | [a0,a1] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                       rw [h]; rfl⟩
  | [a0,a1,a2] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                          rw [h]; rfl⟩
  | [a0,a1,a2,a3] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                             rw [h]; rfl⟩
  | [a0,a1,a2,a3,a4] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                                rw [h]; rfl⟩
  | [a0,a1,a2,a3,a4,a5] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                                   rw [h]; rfl⟩
  | [a0,a1,a2,a3,a4,a5,a6] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                                      rw [h]; rfl⟩
  | [a0,a1,a2,a3,a4,a5,a6,a7] => exact ⟨rfl, fun k => by have h : 9 + k = k + 9 := by omega
                                                         rw [h]; rfl⟩
private theorem check9RowsR_sound {scale w row gap : Int} {forbMask domMask r0 : Nat}
    {fx fy cols : List Int} {frees : List Bool}
    (h : check9RowsR scale w row gap forbMask domMask r0 fx fy cols frees = true)
    (hfy : fy.length = 9)
    {r c : Nat} (hr : r < fx.length) (hc : c < 9)
    (hfr : nthD frees (9 * r + c) false = true)
    (hfb : forbMask.testBit (9 * (r0 + r) + c) = false) :
    let sl := row + nthD cols (9 * r + c) 0 + (nthD fx r 0 + nthD fy c 0) -
      scale * (w * (coord (r0 + r) * coord (r0 + r) + coord c * coord c))
    0 ≤ sl ∧ (sl ≤ gap → domMask.testBit (9 * (r0 + r) + c) = true) := by
  induction fx generalizing r0 cols frees r with
  | nil => cases hr
  | cons fxr fxrs ih =>
    simp only [check9RowsR, Bool.and_eq_true] at h
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, nthD] at hfr hfb ⊢
      have htC := take9_nthD cols 0 c hc
      have htF := take9_nthD frees false c hc
      have hres := check9ColsR_sound h.1 (by omega) (by rw [htF.1]; exact hfr) hfb
      rw [htC.1, cy2List_eq c hc] at hres
      have heq : row + fxr + nthD cols c 0 + nthD fy c 0 -
          scale * (w * (coord r0 * coord r0 + coord c * coord c)) =
          row + nthD cols c 0 + (fxr + nthD fy c 0) -
          scale * (w * (coord r0 * coord r0 + coord c * coord c)) := by omega
      rwa [heq] at hres
    | succ k =>
      have hidx : 9 + (9 * k + c) = 9 * (k + 1) + c := by omega
      have hpos : 9 * (r0 + 1 + k) + c = 9 * (r0 + (k + 1)) + c := by omega
      have hrr : r0 + 1 + k = r0 + (k + 1) := by omega
      have htC := take9_nthD cols 0 c hc
      have htF := take9_nthD frees false c hc
      have hk := ih h.2 (Nat.lt_of_succ_lt_succ hr)
        (by rw [htF.2, hidx]; exact hfr)
        (by rwa [hpos])
      rw [htC.2, hidx, hrr] at hk
      exact hk
private def buildFreeCells (pins : List (Nat × Nat)) : List Bool :=
  (List.range 81).map (fun s => !(pins.any (fun p => p.2 == s)))
private theorem lookupPin_none_of_not_pinned {pins : List (Nat × Nat)} {i : Nat}
    (h : lookupPin pins i = none) : ∀ p, p ∈ pins → p.1 ≠ i := by
  induction pins with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    cases p with
    | mk k v =>
      simp only [lookupPin] at h
      split at h
      · cases h
      · rename_i hne
        intro p' hp'
        cases hp' with
        | head => exact fun heq => hne (beq_iff_eq.mpr heq)
        | tail _ htl => exact ih h p' htl
private theorem buildFreeCells_eq {pins : List (Nat × Nat)} {q : Nat → Nat}
    (ob : ObeysPins pins q) (i : Nat) (hi : i < 81)
    (hqi : q i < 81)
    (hinj : ∀ a b, a < 81 → b < 81 → q a = q b → a = b)
    (hpins_lt : ∀ p, p ∈ pins → p.1 < 81)
    (hnp : lookupPin pins i = none) :
    nthD (buildFreeCells pins) (q i) false = true := by
  have hnth : ∀ (xs : List Nat) (g : Nat → Bool) (k : Nat), k < xs.length →
      nthD (xs.map g) k false = g (nthD xs k 0) := by
    intro xs g k hk
    induction xs generalizing k with
    | nil => cases hk
    | cons a as ih =>
      cases k with | zero => rfl | succ m => exact ih m (Nat.lt_of_succ_lt_succ hk)
  have hrange : ∀ (m k : Nat), k < m → nthD (List.range m) k 0 = k := by
    intro m
    induction m with
    | zero => intro k hk; cases hk
    | succ m ih =>
      intro k hk
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
      | inl hlt =>
        rw [List.range_succ]
        have hleft : ∀ (xs ys : List Nat) (j : Nat), j < xs.length → nthD (xs ++ ys) j 0 = nthD xs j 0 := by
          intro xs ys j hj
          induction xs generalizing j with
          | nil => cases hj
          | cons a as iha =>
            cases j with | zero => rfl | succ r => exact iha r (Nat.lt_of_succ_lt_succ hj)
        rw [hleft _ _ _ (by simp; exact hlt), ih k hlt]
      | inr heq =>
        subst heq
        rw [List.range_succ]
        have hright : ∀ (xs : List Nat) (v : Nat), nthD (xs ++ [v]) xs.length 0 = v := by
          intro xs v; induction xs with | nil => rfl | cons _ as iha => exact iha
        simpa using hright (List.range k) k
  unfold buildFreeCells
  rw [hnth _ _ _ (by simp; exact hqi), hrange 81 (q i) hqi]
  simp only [Bool.not_eq_true', List.any_eq_false]
  intro p hp
  have hneq_i : p.1 ≠ i := lookupPin_none_of_not_pinned hnp p hp
  have hqp : q p.1 = p.2 := ob p hp
  have hne : p.2 ≠ q i := fun heq => hneq_i (hinj p.1 i (hpins_lt p hp) hi (hqp.trans heq))
  simp [beq_false_of_ne hne]
private def checkBands1 (pins : List (Nat × Nat)) (scale : Int) (bands : List Band1) : Bool :=
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify pins scale)
private def checkMenu1 (bands : List Band1) (menu : List (List (Nat × Nat))) : Bool :=
  (menu.length == 81) &&
  let rec go (i : Nat) : List (List (Nat × Nat)) → Bool
    | [] => true
    | m :: ms =>
      isNodupB (m.map Prod.fst) &&
      m.all (fun (bid, slot) =>
        decide (bid < bands.length) &&
        let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
        decide (slot < b.free.length) &&
        (nthD b.free slot 999 == i)) &&
      go (i + 1) ms
  go 0 menu
private def checkMenu1Aux (bands : List Band1) (i : Nat) : List (List (Nat × Nat)) → Bool
  | [] => true
  | m :: ms =>
    isNodupB (m.map Prod.fst) &&
    m.all (fun (bid, slot) =>
      decide (bid < bands.length) &&
      let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
      decide (slot < b.free.length) &&
      (nthD b.free slot 999 == i)) &&
    checkMenu1Aux bands (i + 1) ms
private theorem checkMenu1Aux_sound {bands : List Band1} {i0 : Nat} {menus : List (List (Nat × Nat))}
    (h : checkMenu1Aux bands i0 menus = true)
    {k : Nat} (hk : k < menus.length) :
    ((nthD menus k []).map Prod.fst).Nodup ∧
    ∀ p, p ∈ nthD menus k [] →
      p.1 < bands.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).free.length ∧
      nthD (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).free p.2 999 = i0 + k := by
  induction menus generalizing i0 k with
  | nil => cases hk
  | cons m ms ih =>
    simp only [checkMenu1Aux, Bool.and_eq_true] at h
    cases k with
    | zero =>
      refine ⟨isNodupB_sound h.1.1, fun p hp => ?_⟩
      cases p with
      | mk bid slot =>
        have hm := all_mem h.1.2 hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
        rw [Nat.add_zero]
        exact ⟨hm.1, hm.2.1, hm.2.2⟩
    | succ j =>
      have hj := ih h.2 (Nat.lt_of_succ_lt_succ hk)
      have heq : i0 + 1 + j = i0 + (j + 1) := by omega
      simpa only [nthD, heq] using hj
private def checkS1Rows (pins : List (Nat × Nat)) (scale gap : Int) (bands : List Band1)
    (cols : List Int) (frees : List Bool) (i : Nat) :
    List Int → List Int → List Nat → List Nat → List (List (Nat × Nat)) → Bool
  | [], [], [], [], [] => true
  | w :: ws, row :: rows, forbM :: forbMs, domM :: domMs, m :: ms =>
    let (fx, fy) := menuFeeXY bands m
    let ok := match lookupPin pins i with
      | some sp =>
        let sl := row + nthD cols sp 0 + (nthD fx (sp / 9) 0 + nthD fy (sp % 9) 0) -
          scale * (w * radCell sp)
        decide (0 ≤ sl) && (decide (gap < sl) || domM.testBit sp)
      | none =>
        check9RowsR scale w row gap forbM domM 0 fx fy cols frees
    ok && checkS1Rows pins scale gap bands cols frees (i + 1) ws rows forbMs domMs ms
  | _, _, _, _, _ => false
private theorem menuFeeAt_le_sumBands {bands : List Band1} {m : List (Nat × Nat)} {i s : Nat}
    (hv : ∀ b, b ∈ bands → (∀ j t, 0 ≤ b.grantAt j t) ∧ b.free.Nodup)
    (hnd : (m.map Prod.fst).Nodup)
    (hmem : ∀ p, p ∈ m → p.1 < bands.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).free.length ∧
      nthD (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).free p.2 999 = i) :
    menuFeeAt bands m s ≤
      sumFN (fun bid =>
        let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
        sumFN (fun j => if nthD b.free j 0 == i then b.grantAt j s else 0) (List.range b.free.length))
        (List.range bands.length) := by
  let dflt : Band1 := ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
  let g (bid : Nat) : Int :=
    let b := nthD bands bid dflt
    sumFN (fun j => if nthD b.free j 0 == i then b.grantAt j s else 0) (List.range b.free.length)
  have hgnn : ∀ bid, bid ∈ List.range bands.length → 0 ≤ g bid := by
    intro bid hbid
    have hbv := (hv (nthD bands bid dflt) (mem_nthD bands bid dflt (List.mem_range.mp hbid))).1
    apply sumFN_nonneg
    intro j _
    split
    · exact hbv j s
    · exact Int.le_refl 0
  have heq : menuFeeAt bands m s = sumFN g (m.map Prod.fst) := by
    induction m with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | mk bid slot =>
        have hp := hmem (bid, slot) (List.Mem.head _)
        have hbv := hv (nthD bands bid dflt) (mem_nthD bands bid dflt hp.1)
        have hfree_eq : nthD (nthD bands bid dflt).free slot 0 = i := by
          have : ∀ (xs : List Nat) (k : Nat), k < xs.length → nthD xs k 0 = nthD xs k 999 := by
            intro xs k hk; induction xs generalizing k with
            | nil => cases hk
            | cons _ _ ihx => cases k with | zero => rfl | succ r => exact ihx r (Nat.lt_of_succ_lt_succ hk)
          rw [this _ slot hp.2.1]; exact hp.2.2
        have hsingle : g bid = (nthD bands bid dflt).grantAt slot s := by
          unfold g
          have hnod := hbv.2
          have huniq : ∀ j, j ∈ List.range (nthD bands bid dflt).free.length →
              (nthD (nthD bands bid dflt).free j 0 == i) = (j == slot) := by
            intro j hj
            have hjl := List.mem_range.mp hj
            by_cases hjs : j = slot
            · subst hjs; simp [hfree_eq]
            · have hne : nthD (nthD bands bid dflt).free j 0 ≠ nthD (nthD bands bid dflt).free slot 0 := by
                intro he
                have hinj : ∀ (xs : List Nat) (a b : Nat), xs.Nodup → a < xs.length → b < xs.length →
                    nthD xs a 0 = nthD xs b 0 → a = b := by
                  intro xs a b hnd' ha hb heq'
                  induction xs generalizing a b with
                  | nil => cases ha
                  | cons x xs ihx =>
                    have hxa := List.nodup_cons.mp hnd'
                    cases a with
                    | zero =>
                      cases b with
                      | zero => rfl
                      | succ b' =>
                        simp only [nthD] at heq'
                        exfalso; exact hxa.1 (heq'.symm ▸ mem_nthD xs b' 0 (Nat.lt_of_succ_lt_succ hb))
                    | succ a' =>
                      cases b with
                      | zero =>
                        simp only [nthD] at heq'
                        exfalso; exact hxa.1 (heq' ▸ mem_nthD xs a' 0 (Nat.lt_of_succ_lt_succ ha))
                      | succ b' =>
                        exact congrArg Nat.succ (ihx a' b' hxa.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) heq')
                exact hjs (hinj _ j slot hnod hjl hp.2.1 he)
              rw [hfree_eq] at hne
              simp [beq_false_of_ne hne, beq_false_of_ne hjs]
          have hcongr := sumFN_congr (xs := List.range (nthD bands bid dflt).free.length)
            (f := fun j => if nthD (nthD bands bid dflt).free j 0 == i then (nthD bands bid dflt).grantAt j s else 0)
            (g := fun j => if j == slot then (nthD bands bid dflt).grantAt j s else 0)
            (fun j hj => by rw [huniq j hj])
          rw [hcongr, sumFN_ite_eq slot hp.2.1]
        dsimp only [dflt] at hsingle
        simp only [menuFeeAt, List.map_cons, sumFN, hsingle,
          ih (List.nodup_cons.mp hnd).2 (fun x hx => hmem x (List.Mem.tail _ hx))]
  rw [heq]
  exact sumFN_sublist_le hnd (fun bid hbid => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbid
    exact List.mem_range.mpr (hmem p hp).1) hgnn
private theorem checkS1Rows_sound {pins : List (Nat × Nat)} {scale gap : Int} {bands : List Band1}
    {cols : List Int} {frees : List Bool} {i0 : Nat}
    {ws rows : List Int} {forbMs domMs : List Nat} {menus : List (List (Nat × Nat))}
    (h : checkS1Rows pins scale gap bands cols frees i0 ws rows forbMs domMs menus = true)
    (hmn : checkMenu1Aux bands i0 menus = true)
    (hrx9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 9)
    (hry9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 9)
    (hbL : ∀ b, b ∈ bands → b.rX.length = b.free.length ∧ b.rY.length = b.free.length)
    (q : Bij81) (ob : ObeysPins pins q.f)
    (hpins_lt : ∀ p, p ∈ pins → p.1 < 81)
    (hfrees : frees = buildFreeCells pins)
    (hforb : ∀ k, k < forbMs.length → (nthD forbMs k 0).testBit (q.f (i0 + k)) = false)
    (hlt : i0 + ws.length ≤ 81)
    {k : Nat} (hk : k < ws.length) :
    let i := i0 + k
    let sl := nthD rows k 0 + nthD cols (q.f i) 0 + menuFeeAt bands (nthD menus k []) (q.f i) -
      scale * (nthD ws k 0 * radCell (q.f i))
    0 ≤ sl ∧ (sl ≤ gap → (nthD domMs k 0).testBit (q.f i) = true) := by
  induction ws generalizing i0 rows forbMs domMs menus k with
  | nil => cases hk
  | cons w ws ih =>
    cases rows with | nil => simp [checkS1Rows] at h | cons row rows =>
    cases forbMs with | nil => simp [checkS1Rows] at h | cons forbM forbMs =>
    cases domMs with | nil => simp [checkS1Rows] at h | cons domM domMs =>
    cases menus with | nil => simp [checkS1Rows] at h | cons m menus =>
    simp only [checkS1Rows, checkMenu1Aux, Bool.and_eq_true] at h hmn
    cases k with
    | zero =>
      simp only [Nat.add_zero, nthD] at hforb ⊢
      have hmb : ∀ p, p ∈ m → p.1 < bands.length ∧
          p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rX.length ∧
          p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rY.length := by
        intro p hp
        have hm := all_mem hmn.1.2 hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        have hbl := hbL _ (mem_nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩ hm.1)
        exact ⟨hm.1, by omega, by omega⟩
      have hfee_eq := menuFeeXY_eq bands m hrx9 hry9 hmb (q.f i0)
      have hfy_len := (menuFeeXY_len bands m hrx9 hry9 hmb).2
      have hfx_len := (menuFeeXY_len bands m hrx9 hry9 hmb).1
      cases hlp : lookupPin pins i0 with
      | some sp =>
        have hqi : q.f i0 = sp := lookupPin_sound ob hlp
        have hok := h.1
        simp only [hlp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
        rw [hqi] at hfee_eq ⊢
        rw [hfee_eq] at hok
        exact ⟨hok.1, fun hle => by
          rcases hok.2 with hgt | htb
          · exfalso; omega
          · exact htb⟩
      | none =>
        simp only [hlp] at h
        have hi0_lt : i0 < 81 := by simp at hlt; omega
        have hqi_lt : q.f i0 < 81 := q.flt i0 hi0_lt
        let rr := q.f i0 / 9; let cc := q.f i0 % 9
        have hrr : rr < 9 := by omega
        have hcc : cc < 9 := Nat.mod_lt _ (by decide)
        have hrc : 9 * rr + cc = q.f i0 := by omega
        have hfr : nthD frees (9 * rr + cc) false = true := by
          rw [hrc, hfrees]
          exact buildFreeCells_eq ob i0 hi0_lt hqi_lt (fun a b ha hb he => by
            have := congrArg q.inv he; rwa [q.li a ha, q.li b hb] at this) hpins_lt hlp
        have hfb : forbM.testBit (9 * (0 + rr) + cc) = false := by
          rw [Nat.zero_add, hrc]
          simpa [Nat.add_zero, nthD] using hforb 0 (Nat.succ_pos _)
        have hres := check9RowsR_sound h.1 hfy_len (by omega) hcc hfr hfb
        simp only [Nat.zero_add, hrc] at hres
        rw [← hfee_eq]
        have heq_sl : row + nthD cols (q.f i0) 0 +
            (nthD (menuFeeXY bands m).1 rr 0 + nthD (menuFeeXY bands m).2 cc 0) -
            scale * (w * radCell (q.f i0)) =
            row + nthD cols (q.f i0) 0 +
            (nthD (menuFeeXY bands m).1 rr 0 + nthD (menuFeeXY bands m).2 cc 0) -
            scale * (w * (coord rr * coord rr + coord cc * coord cc)) := rfl
        rwa [heq_sl]
    | succ j =>
      have hih := ih h.2 hmn.2
        (fun k' hk' => by
          have heq : i0 + 1 + k' = i0 + (k' + 1) := by omega
          simpa [nthD, heq] using hforb (k' + 1) (Nat.succ_lt_succ hk'))
        (by simp at hlt ⊢; omega) (Nat.lt_of_succ_lt_succ hk)
      have heq : i0 + 1 + j = i0 + (j + 1) := by omega
      simpa only [nthD, heq] using hih
private def checkS1 (pins : List (Nat × Nat)) (scale gap : Int)
    (rows cols : List Int) (forbMs domMs : List Nat)
    (bands : List Band1) (menus : List (List (Nat × Nat))) : Bool :=
  decide (0 < scale) &&
  (rows.length == 81) && (cols.length == 81) &&
  (forbMs.length == 81) && (domMs.length == 81) && (menus.length == 81) &&
  pins.all (fun p => decide (p.1 < 81)) &&
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify pins scale) &&
  checkMenu1Aux bands 0 menus &&
  checkS1Rows pins scale gap bands cols (buildFreeCells pins) 0 W9 rows forbMs domMs menus
private theorem checkS1_sound {pins : List (Nat × Nat)} {scale gap : Int}
    {rows cols : List Int} {forbMs domMs : List Nat}
    {bands : List Band1} {menus : List (List (Nat × Nat))}
    (h : checkS1 pins scale gap rows cols forbMs domMs bands menus = true)
    (q : Bij81) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false) :
    let total := sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands
    scale * scoreLHS q.f ≤ total ∧
    (∀ i, i < 81 → total - scale * scoreLHS q.f ≤ gap → (nthD domMs i 0).testBit (q.f i) = true) := by
  simp only [checkS1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, hrowsL⟩, hcolsL⟩, hforbL⟩, _⟩, hmenuL⟩, hpinsLt⟩, hndD⟩, hbV⟩, hmn⟩, hs1r⟩
  let dflt : Band1 := ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
  have hpins_lt : ∀ p, p ∈ pins → p.1 < 81 := fun p hp =>
    of_decide_eq_true (all_mem (p := fun x : Nat × Nat => decide (x.1 < 81)) hpinsLt hp)
  have hrx9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 9 := by
    intro b hb r hr
    have hv := all_mem hbV hb
    simp only [Band1.verify, Bool.and_eq_true] at hv
    have go : ∀ (m rt bi : Int) (cl : Nat) (rs ps : List (List Int)),
        checkAxisAux m rt bi cl rs ps = true → ∀ x, x ∈ rs → x.length = 9 := by
      intro m rt bi cl rs ps hc x hx
      induction rs generalizing cl ps with
      | nil => cases hx
      | cons a as iha =>
        cases ps with | nil => cases hc | cons p ps' =>
        cases ps' with | nil => cases hc | cons q' qs' =>
        simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at hc
        cases hx with
        | head => exact hc.1.1.1.1.1
        | tail _ ht => exact iha (cl + 8) (q' :: qs') hc.2 ht
    cases hpx : b.pX with
    | nil => simp [checkAxis, hpx] at hv
    | cons p ps => cases p with | nil => simp [checkAxis, hpx] at hv | cons p0 p' =>
      cases p' with | cons _ _ => simp [checkAxis, hpx] at hv | nil =>
        have hax := hv.1.2
        simp only [checkAxis, hpx, Bool.and_eq_true] at hax
        exact go _ _ _ 1 b.rX ([p0] :: ps) hax.2 r hr
  have hry9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 9 := by
    intro b hb r hr
    have hv := all_mem hbV hb
    simp only [Band1.verify, Bool.and_eq_true] at hv
    have go : ∀ (m rt bi : Int) (cl : Nat) (rs ps : List (List Int)),
        checkAxisAux m rt bi cl rs ps = true → ∀ x, x ∈ rs → x.length = 9 := by
      intro m rt bi cl rs ps hc x hx
      induction rs generalizing cl ps with
      | nil => cases hx
      | cons a as iha =>
        cases ps with | nil => cases hc | cons p ps' =>
        cases ps' with | nil => cases hc | cons q' qs' =>
        simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at hc
        cases hx with
        | head => exact hc.1.1.1.1.1
        | tail _ ht => exact iha (cl + 8) (q' :: qs') hc.2 ht
    cases hpy : b.pY with
    | nil => simp [checkAxis, hpy] at hv
    | cons p ps => cases p with | nil => simp [checkAxis, hpy] at hv | cons p0 p' =>
      cases p' with | cons _ _ => simp [checkAxis, hpy] at hv | nil =>
        have hax := hv.2
        simp only [checkAxis, hpy, Bool.and_eq_true] at hax
        exact go _ _ _ 1 b.rY ([p0] :: ps) hax.2 r hr
  have hbL : ∀ b, b ∈ bands → b.rX.length = b.free.length ∧ b.rY.length = b.free.length := by
    intro b hb
    have hv := all_mem hbV hb
    simp only [Band1.verify, Bool.and_eq_true, beq_iff_eq] at hv
    exact ⟨hv.1.1.1.2, hv.1.1.2⟩
  have hrow_res : ∀ i, i < 81 →
      let sl := nthD rows i 0 + nthD cols (q.f i) 0 + menuFeeAt bands (nthD menus i []) (q.f i) -
        scale * (nthD W9 i 0 * radCell (q.f i))
      0 ≤ sl ∧ (sl ≤ gap → (nthD domMs i 0).testBit (q.f i) = true) := by
    intro i hi
    have := checkS1Rows_sound hs1r hmn hrx9 hry9 hbL q ob hpins_lt rfl
      (fun k hk => by simp at hk ⊢; exact hforb k (by omega))
      (by simp [W9]) (k := i) (by simp [W9]; exact hi)
    simpa only [Nat.zero_add] using this
  let slFn (i : Nat) : Int :=
    nthD rows i 0 + nthD cols (q.f i) 0 + menuFeeAt bands (nthD menus i []) (q.f i) -
      scale * (nthD W9 i 0 * radCell (q.f i))
  have hsl_nn : ∀ i, i ∈ List.range 81 → 0 ≤ slFn i :=
    fun i hi => (hrow_res i (List.mem_range.mp hi)).1
  have hbv_info : ∀ b, b ∈ bands →
      b.d ≤ 40 ∧ (∀ j s, 0 ≤ b.grantAt j s) ∧ b.free.Nodup ∧
      (∀ x, x ∈ b.free → x < 81) ∧
      b.sumGrants q.f ≤ b.mX + b.mY + scale * penalty9 q.f b.d := by
    intro b hb
    have hv := all_mem hbV hb
    simp only [Band1.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hbX⟩, hbY⟩, hrxL⟩, hryL⟩, haxX⟩, haxY⟩
    obtain ⟨hmany, hd40, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hnnX := checkAxis_rows_nonneg haxX
    have hnnY := checkAxis_rows_nonneg haxY
    have hgnn : ∀ j s, 0 ≤ b.grantAt j s := fun j s => by
      unfold Band1.grantAt; have := hnnX j (s / 9); have := hnnY j (s % 9); omega
    have hbx := checkAxis_bound haxX (b.free.map (fun i => q.f i / 9))
      (by simp [hrxL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; have := q.flt i (hflt i hi); omega)
    have hby := checkAxis_bound haxY (b.free.map (fun i => q.f i % 9))
      (by simp [hryL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; exact Nat.mod_lt _ (by decide))
    have hsumX : sumFN (fun i => coord (q.f i / 9)) (groupList b.d) =
        b.bX + 2 * (sumListNat (b.free.map (fun i => q.f i / 9)) : Int) := by
      have hfz : frozenSumCoord pins b.frozen (fun s => coord (s / 9)) = sumFN (fun i => coord (q.f i / 9)) b.frozen :=
        frozenSumCoord_eq ob b.frozen (fun s => coord (s / 9)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbX]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 9)) (groupList b.d) =
        b.bY + 2 * (sumListNat (b.free.map (fun i => q.f i % 9)) : Int) := by
      have hfz : frozenSumCoord pins b.frozen (fun s => coord (s % 9)) = sumFN (fun i => coord (q.f i % 9)) b.frozen :=
        frozenSumCoord_eq ob b.frozen (fun s => coord (s % 9)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbY]; omega
    refine ⟨hd40, hgnn, hnd, hflt, ?_⟩
    unfold Band1.sumGrants Band1.grantAt
    have hadd := sumFN_add
      (fun j => nthD (nthD b.rX j []) (q.f (nthD b.free j 0) / 9) 0)
      (fun j => nthD (nthD b.rY j []) (q.f (nthD b.free j 0) % 9) 0)
      (List.range b.free.length)
    rw [hadd, ← sumAxisRows_eq_range b.rX b.free (fun i => q.f i / 9) hrxL,
        ← sumAxisRows_eq_range b.rY b.free (fun i => q.f i % 9) hryL]
    simp only [penalty9, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hbx hby
    rw [Int.mul_add, Int.mul_add]
    omega
  have hfee_le : sumFN (fun i => menuFeeAt bands (nthD menus i []) (q.f i)) (List.range 81) ≤
      sumFN (fun bid => (nthD bands bid dflt).sumGrants q.f) (List.range bands.length) := by
    have hstep1 : sumFN (fun i => menuFeeAt bands (nthD menus i []) (q.f i)) (List.range 81) ≤
        sumFN (fun i => sumFN (fun bid =>
          let b := nthD bands bid dflt
          sumFN (fun j => if nthD b.free j 0 == i then b.grantAt j (q.f i) else 0)
            (List.range b.free.length)) (List.range bands.length)) (List.range 81) := by
      apply sumFN_le_sumFN
      intro i hi
      have hm_i := checkMenu1Aux_sound hmn (k := i) (by rw [hmenuL]; exact List.mem_range.mp hi)
      simp only [Nat.zero_add] at hm_i
      exact menuFeeAt_le_sumBands
        (fun b hb => ⟨(hbv_info b hb).2.1, (hbv_info b hb).2.2.1⟩) hm_i.1 hm_i.2
    refine Int.le_trans hstep1 ?_
    rw [sumFN_swap]
    apply sumFN_le_sumFN
    intro bid hbid
    let b := nthD bands bid dflt
    have hbi := hbv_info b (mem_nthD bands bid dflt (List.mem_range.mp hbid))
    have hsw : sumFN (fun i => sumFN (fun j => if nthD b.free j 0 == i then b.grantAt j (q.f i) else 0)
        (List.range b.free.length)) (List.range 81) =
      sumFN (fun j => sumFN (fun i => if nthD b.free j 0 == i then b.grantAt j (q.f i) else 0)
        (List.range 81)) (List.range b.free.length) := sumFN_swap _ _ _
    rw [hsw]
    apply sumFN_le_sumFN
    intro j hj
    have hjl := List.mem_range.mp hj
    have hk_lt : nthD b.free j 0 < 81 := hbi.2.2.2.1 _ (mem_nthD b.free j 0 hjl)
    have heq_ite : sumFN (fun i => if nthD b.free j 0 == i then b.grantAt j (q.f i) else 0) (List.range 81) =
        sumFN (fun i => if i == nthD b.free j 0 then b.grantAt j (q.f i) else 0) (List.range 81) := by
      apply sumFN_congr
      intro i _
      by_cases h' : i = nthD b.free j 0
      · subst h'; simp
      · have h1 : (nthD b.free j 0 == i) = false := beq_false_of_ne (Ne.symm h')
        have h2 : (i == nthD b.free j 0) = false := beq_false_of_ne h'
        simp [h1, h2]
    rw [heq_ite, sumFN_ite_eq (nthD b.free j 0) hk_lt]
  have hsumElem_eq : ∀ (bs : List Band1) (f : Band1 → Int),
      sumFN (fun bid => f (nthD bs bid dflt)) (List.range bs.length) = sumElem f bs := by
    intro bs f
    induction bs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.length_cons, sumElem]
      rw [List.range_succ_eq_map, sumFN_cons]
      have hmap : ∀ (l : List Nat),
          sumFN (fun bid => f (nthD (a :: as) bid dflt)) (l.map (· + 1)) =
          sumFN (fun bid => f (nthD as bid dflt)) l := by
        intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
      rw [hmap, ih]; rfl
  have hbands_le : sumFN (fun bid => (nthD bands bid dflt).sumGrants q.f) (List.range bands.length) ≤
      sumElem (fun b => b.mX + b.mY) bands + scale * sumFN (penalty9 q.f) (List.range 41) := by
    have h1 := sumFN_le_sumFN (xs := List.range bands.length)
      (f := fun bid => (nthD bands bid dflt).sumGrants q.f)
      (g := fun bid => (nthD bands bid dflt).mX + (nthD bands bid dflt).mY +
        scale * penalty9 q.f (nthD bands bid dflt).d)
      (fun bid hbid => (hbv_info _ (mem_nthD bands bid dflt (List.mem_range.mp hbid))).2.2.2.2)
    rw [sumFN_add, sumFN_mul_left, hsumElem_eq bands (fun b => b.mX + b.mY)] at h1
    have hmap_pen : sumFN (fun bid => penalty9 q.f (nthD bands bid dflt).d) (List.range bands.length) =
        sumFN (penalty9 q.f) (bands.map (·.d)) := by
      have go : ∀ (bs : List Band1),
          sumFN (fun bid => penalty9 q.f (nthD bs bid dflt).d) (List.range bs.length) =
          sumFN (penalty9 q.f) (bs.map (·.d)) := by
        intro bs; induction bs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, sumFN]
          rw [List.range_succ_eq_map, sumFN_cons]
          have hm : ∀ (l : List Nat),
              sumFN (fun bid => penalty9 q.f (nthD (a :: as) bid dflt).d) (l.map (· + 1)) =
              sumFN (fun bid => penalty9 q.f (nthD as bid dflt).d) l := by
            intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
          rw [hm, ih]; rfl
      exact go bands
    rw [hmap_pen] at h1
    have hsub_pen : sumFN (penalty9 q.f) (bands.map (·.d)) ≤ sumFN (penalty9 q.f) (List.range 41) := by
      apply sumFN_sublist_le (isNodupB_sound hndD)
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
        have hd40 := (hbv_info b hb).1
        exact List.mem_range.mpr (by omega)
      · intro d _; exact penalty9_nonneg q.f d
    have hmul_pen := Int.mul_le_mul_of_nonneg_left hsub_pen (Int.le_of_lt hpos)
    omega
  have hsl_sum : sumFN slFn (List.range 81) =
      (sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands) - scale * scoreLHS q.f -
      ((sumElem (fun b => b.mX + b.mY) bands + scale * sumFN (penalty9 q.f) (List.range 41)) -
        sumFN (fun i => menuFeeAt bands (nthD menus i []) (q.f i)) (List.range 81)) := by
    have hrow_eq : sumFN (fun i => nthD rows i 0) (List.range 81) = sumI rows := by
      rw [sumI_eq_sumFN, hrowsL]
    have hcol_eq : sumFN (fun i => nthD cols (q.f i) 0) (List.range 81) = sumI cols := by
      rw [sumFN_bij (f := fun s => nthD cols s 0) q.flt q.li, sumI_eq_sumFN, hcolsL]
    unfold slFn scoreLHS
    rw [sumFN_sub, sumFN_add, sumFN_add, sumFN_mul_left, hrow_eq, hcol_eq, Int.mul_sub]
    omega
  have hmain_le : sumFN slFn (List.range 81) ≤
      (sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands) - scale * scoreLHS q.f := by
    omega
  have htot_nonneg : 0 ≤ sumFN slFn (List.range 81) := sumFN_nonneg hsl_nn
  refine ⟨by omega, fun i hi hgap => ?_⟩
  have hsl_i : slFn i ≤ sumFN slFn (List.range 81) :=
    sumFN_single_le hsl_nn (List.mem_range.mpr hi)
  have hsl_le : slFn i ≤ gap := by omega
  dsimp only [slFn] at hsl_le
  exact (hrow_res i hi).2 hsl_le
private def checkS2DomRow (scale w row : Int) (i : Nat) (cols : List Int) (bands : List BandAny)
    (menu : List Nat) (domRow : List Nat) : Bool :=
  domRow.all fun s =>
    let fee := sumElem (fun bid => (nthD bands bid (BandAny.b0 0 0 0 0 [])).grant i s) menu
    decide (scale * (w * radCell s) ≤ row + nthD cols s 0 + fee)
private def checkS2Rows (pins : List (Nat × Nat)) (scale : Int) (bands : List BandAny)
    (cols : List Int) (i : Nat) :
    List Int → List Int → List (List Nat) → List (List Nat) → Bool
  | [], [], [], [] => true
  | w :: ws, row :: rows, m :: ms, dom :: doms =>
    let ok := match lookupPin pins i with
      | some sp =>
        let fee := sumElem (fun bid => (nthD bands bid (BandAny.b0 0 0 0 0 [])).grant i sp) m
        decide (scale * (w * radCell sp) ≤ row + nthD cols sp 0 + fee)
      | none =>
        checkS2DomRow scale w row i cols bands m dom
    ok && checkS2Rows pins scale bands cols (i + 1) ws rows ms doms
  | _, _, _, _ => false
private theorem checkS2Rows_sound {pins : List (Nat × Nat)} {scale : Int} {bands : List BandAny}
    {cols : List Int} {i0 : Nat} {ws rows : List Int} {menus doms : List (List Nat)}
    (h : checkS2Rows pins scale bands cols i0 ws rows menus doms = true)
    (q : Bij81) (ob : ObeysPins pins q.f)
    (hdom : ∀ k, k < doms.length → q.f (i0 + k) ∈ nthD doms k [])
    {k : Nat} (hk : k < ws.length) :
    scale * (nthD ws k 0 * radCell (q.f (i0 + k))) ≤
      nthD rows k 0 + nthD cols (q.f (i0 + k)) 0 +
      sumElem (fun bid => (nthD bands bid (BandAny.b0 0 0 0 0 [])).grant (i0 + k) (q.f (i0 + k)))
        (nthD menus k []) := by
  induction ws generalizing i0 rows menus doms k with
  | nil => cases hk
  | cons w ws ih =>
    cases rows with | nil => simp [checkS2Rows] at h | cons row rows =>
    cases menus with | nil => simp [checkS2Rows] at h | cons m menus =>
    cases doms with | nil => simp [checkS2Rows] at h | cons dom doms =>
    simp only [checkS2Rows, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [Nat.add_zero, nthD]
      cases hlp : lookupPin pins i0 with
      | some sp =>
        have hqi := lookupPin_sound ob hlp
        simp only [hlp, decide_eq_true_eq] at h
        rw [hqi]; exact h.1
      | none =>
        simp only [hlp] at h
        have hd : q.f i0 ∈ dom := by simpa [Nat.add_zero, nthD] using hdom 0 (Nat.succ_pos _)
        have hok := all_mem h.1 hd
        simpa [decide_eq_true_eq] using hok
    | succ j =>
      have hih := ih h.2 (fun k' hk' => by
        have heq : i0 + 1 + k' = i0 + (k' + 1) := by omega
        simpa [nthD, heq] using hdom (k' + 1) (Nat.succ_lt_succ hk')) (Nat.lt_of_succ_lt_succ hk)
      have heq : i0 + 1 + j = i0 + (j + 1) := by omega
      simpa only [nthD, heq] using hih
private def checkS2 (pins : List (Nat × Nat)) (scale : Int) (rows cols : List Int)
    (domL : List (List Nat)) (bands : List BandAny) (menus : List (List Nat)) : Bool :=
  decide (0 < scale) &&
  (rows.length == 81) && (cols.length == 81) && (domL.length == 81) && (menus.length == 81) &&
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify pins domL scale) &&
  menus.all (fun m => isNodupB m && m.all (fun bid => decide (bid < bands.length))) &&
  checkS2Rows pins scale bands cols 0 W9 rows menus domL
private theorem sumFN_eq_sumElem (f : Nat → Int) (xs : List Nat) :
    sumFN f xs = sumElem f xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sumFN, sumElem, ih]
private theorem checkS2_sound {pins : List (Nat × Nat)} {scale : Int}
    {rows cols : List Int} {domL : List (List Nat)}
    {bands : List BandAny} {menus : List (List Nat)}
    (h : checkS2 pins scale rows cols domL bands menus = true)
    (q : Bij81) (ob : ObeysPins pins q.f)
    (hdom : ∀ i, i < 81 → q.f i ∈ nthD domL i []) :
    scale * scoreLHS q.f ≤ sumI rows + sumI cols + sumElem BandAny.margin bands := by
  simp only [checkS2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hpos, hrowsL⟩, hcolsL⟩, hdomLL⟩, hmenuL⟩, hndD⟩, hbV⟩, hmV⟩, hs2r⟩
  let dflt : BandAny := BandAny.b0 0 0 0 0 []
  have hfee_le : ∀ i, i < 81 →
      sumElem (fun bid => (nthD bands bid dflt).grant i (q.f i)) (nthD menus i []) ≤
      sumFN (fun bid => (nthD bands bid dflt).grant i (q.f i)) (List.range bands.length) := by
    intro i hi
    rw [← sumFN_eq_sumElem]
    have hm := all_mem hmV (mem_nthD menus i [] (by omega))
    simp only [Bool.and_eq_true] at hm
    apply sumFN_sublist_le (isNodupB_sound hm.1)
    · intro bid hbid
      have hlt := all_mem hm.2 hbid
      exact List.mem_range.mpr (decide_eq_true_eq.mp hlt)
    · intro bid hbid
      exact BandAny_grant_nonneg (all_mem hbV (mem_nthD bands bid dflt (List.mem_range.mp hbid))) i (q.f i)
  have hrows : sumFN (fun i => scale * (nthD W9 i 0 * radCell (q.f i))) (List.range 81) ≤
      sumFN (fun i => nthD rows i 0 + nthD cols (q.f i) 0 +
        sumFN (fun bid => (nthD bands bid dflt).grant i (q.f i)) (List.range bands.length))
        (List.range 81) := by
    apply sumFN_le_sumFN
    intro i hi
    have hil := List.mem_range.mp hi
    have h1 := checkS2Rows_sound hs2r q ob (fun k hk => by simp; exact hdom k (by omega))
      (k := i) (by simp [W9]; exact hil)
    simp only [Nat.zero_add] at h1
    have h2 := hfee_le i hil
    have h1' : scale * (nthD W9 i 0 * radCell (q.f i)) ≤
        nthD rows i 0 + nthD cols (q.f i) 0 +
        sumElem (fun bid => (nthD bands bid dflt).grant i (q.f i)) (nthD menus i []) := h1
    omega
  have hr_eq : sumFN (fun i => nthD rows i 0) (List.range 81) = sumI rows := by
    rw [sumI_eq_sumFN, hrowsL]
  have hc_eq : sumFN (fun s => nthD cols s 0) (List.range 81) = sumI cols := by
    rw [sumI_eq_sumFN, hcolsL]
  have hc_bij : sumFN (fun i => nthD cols (q.f i) 0) (List.range 81) = sumI cols := by
    rw [sumFN_bij (f := fun s => nthD cols s 0) q.flt q.li, hc_eq]
  rw [sumFN_mul_left, sumFN_add, sumFN_add, hr_eq, hc_bij, sumFN_swap] at hrows
  have hbands_le : sumFN (fun bid => sumFN (fun i => (nthD bands bid dflt).grant i (q.f i)) (List.range 81))
      (List.range bands.length) ≤
      sumElem BandAny.margin bands + scale * sumFN (penalty9 q.f) (List.range 41) := by
    have h1 := sumFN_le_sumFN (xs := List.range bands.length)
      (f := fun bid => sumFN (fun i => (nthD bands bid dflt).grant i (q.f i)) (List.range 81))
      (g := fun bid => (nthD bands bid dflt).margin + scale * penalty9 q.f (nthD bands bid dflt).d)
      (fun bid hbid => (BandAny_verify_sound (all_mem hbV (mem_nthD bands bid dflt (List.mem_range.mp hbid))) q ob hdom).2)
    have hsumElem_eq : ∀ (bs : List BandAny) (f : BandAny → Int),
        sumFN (fun bid => f (nthD bs bid dflt)) (List.range bs.length) = sumElem f bs := by
      intro bs f; induction bs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.length_cons, sumElem]
        rw [List.range_succ_eq_map, sumFN_cons]
        have hm : ∀ (l : List Nat),
            sumFN (fun bid => f (nthD (a :: as) bid dflt)) (l.map (· + 1)) =
            sumFN (fun bid => f (nthD as bid dflt)) l := by
          intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
        rw [hm, ih]; rfl
    rw [sumFN_add, sumFN_mul_left, hsumElem_eq bands BandAny.margin] at h1
    have hmap_pen : sumFN (fun bid => penalty9 q.f (nthD bands bid dflt).d) (List.range bands.length) =
        sumFN (penalty9 q.f) (bands.map (·.d)) := by
      have go : ∀ (bs : List BandAny),
          sumFN (fun bid => penalty9 q.f (nthD bs bid dflt).d) (List.range bs.length) =
          sumFN (penalty9 q.f) (bs.map (·.d)) := by
        intro bs; induction bs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, sumFN]
          rw [List.range_succ_eq_map, sumFN_cons]
          have hm : ∀ (l : List Nat),
              sumFN (fun bid => penalty9 q.f (nthD (a :: as) bid dflt).d) (l.map (· + 1)) =
              sumFN (fun bid => penalty9 q.f (nthD as bid dflt).d) l := by
            intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
          rw [hm, ih]; rfl
      exact go bands
    rw [hmap_pen] at h1
    have hsub_pen : sumFN (penalty9 q.f) (bands.map (·.d)) ≤ sumFN (penalty9 q.f) (List.range 41) := by
      apply sumFN_sublist_le (isNodupB_sound hndD)
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
        have hd40 := (BandAny_verify_sound (all_mem hbV hb) q ob hdom).1
        exact List.mem_range.mpr (by omega)
      · intro d _; exact penalty9_nonneg q.f d
    have hmul_pen := Int.mul_le_mul_of_nonneg_left hsub_pen (Int.le_of_lt hpos)
    omega
  unfold scoreLHS
  rw [Int.mul_sub]
  omega
private def checkDomMasks (domL : List (List Nat)) (domMs : List Nat) : Bool :=
  match domL, domMs with
  | [], [] => true
  | d :: ds, m :: ms => (maskOf d == m) && checkDomMasks ds ms
  | _, _ => false
private theorem checkDomMasks_sound {domL : List (List Nat)} {domMs : List Nat}
    (h : checkDomMasks domL domMs = true) :
    ∀ i k, i < domL.length → (nthD domMs i 0).testBit k = true → k ∈ nthD domL i [] := by
  induction domL generalizing domMs with
  | nil => intro _ _ hi; cases hi
  | cons d ds ih =>
    cases domMs with
    | nil => simp [checkDomMasks] at h
    | cons m ms =>
      simp only [checkDomMasks, Bool.and_eq_true, beq_iff_eq] at h
      intro i k hi htb
      cases i with
      | zero => exact mem_of_maskOf h.1 htb
      | succ j => exact ih h.2 j k (Nat.lt_of_succ_lt_succ hi) htb
private theorem kill_by_S1 {pins : List (Nat × Nat)} {scale : Int}
    {rows cols : List Int} {forbMs domMs : List Nat}
    {bands : List Band1} {menus : List (List (Nat × Nat))} {cap : Int}
    (hc : checkS1 pins scale (-1) rows cols forbMs domMs bands menus = true)
    (htot : sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands < scale * (4 * (cap + 1)))
    (hpos : 0 < scale)
    (q : Bij81) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (cap + 1) := by
  have h1 := (checkS1_sound hc q ob hforb).1
  by_cases hge : 4 * (cap + 1) ≤ scoreLHS q.f
  · exfalso
    have := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpos)
    omega
  · omega
private theorem kill_by_S1S2 {pins : List (Nat × Nat)} {sc1 sc2 gap1 : Int}
    {rows1 cols1 : List Int} {forbMs domMs : List Nat}
    {bands1 : List Band1} {menus1 : List (List (Nat × Nat))}
    {rows2 cols2 : List Int} {domL : List (List Nat)}
    {bands2 : List BandAny} {menus2 : List (List Nat)} {cap : Int}
    (hc1 : checkS1 pins sc1 gap1 rows1 cols1 forbMs domMs bands1 menus1 = true)
    (hgap1 : sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - sc1 * (4 * (cap + 1)) ≤ gap1)
    (hdm : checkDomMasks domL domMs = true)
    (hdomL : domL.length = 81)
    (hc2 : checkS2 pins sc2 rows2 cols2 domL bands2 menus2 = true)
    (htot2 : sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < sc2 * (4 * (cap + 1)))
    (hpos1 : 0 < sc1) (hpos2 : 0 < sc2)
    (q : Bij81) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (cap + 1) := by
  by_cases hge : 4 * (cap + 1) ≤ scoreLHS q.f
  · exfalso
    have hmul1 := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpos1)
    have h1 := checkS1_sound hc1 q ob hforb
    have hdom : ∀ i, i < 81 → q.f i ∈ nthD domL i [] := fun i hi =>
      checkDomMasks_sound hdm i (q.f i) (by omega) (h1.2 i hi (by omega))
    have h2 := checkS2_sound hc2 q ob hdom
    have hmul2 := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpos2)
    omega
  · omega
private theorem list_all_of_take_drop {α : Type} {p : α → Bool} (k : Nat) (l : List α)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

private def checkS2NoBands (pins : List (Nat × Nat)) (scale : Int) (rows cols : List Int)
    (domL : List (List Nat)) (bands : List BandAny) (menus : List (List Nat)) : Bool :=
  decide (0 < scale) &&
  (rows.length == 81) && (cols.length == 81) && (domL.length == 81) && (menus.length == 81) &&
  isNodupB (bands.map (·.d)) &&
  menus.all (fun m => isNodupB m && m.all (fun bid => decide (bid < bands.length))) &&
  checkS2Rows pins scale bands cols 0 W9 rows menus domL

private theorem checkS2_of_parts {pins : List (Nat × Nat)} {scale : Int}
    {rows cols : List Int} {domL : List (List Nat)} {bands : List BandAny} {menus : List (List Nat)}
    (hnb : checkS2NoBands pins scale rows cols domL bands menus = true)
    (hb : bands.all (fun b => b.verify pins domL scale) = true) :
    checkS2 pins scale rows cols domL bands menus = true := by
  unfold checkS2; unfold checkS2NoBands at hnb
  simp only [Bool.and_eq_true] at hnb ⊢
  rcases hnb with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hb⟩, h7⟩, h8⟩


private theorem coordinate_var {ι : Type*} (s : Finset ι) (x : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, (x i) ^ 2) - (∑ i ∈ s, x i) ^ 2) := by
  have row (i : ι) :
      (∑ j ∈ s, (x i - x j) ^ 2) =
      (s.card : ℤ) * (x i) ^ 2 - (2 * x i) * (∑ j ∈ s, x j) + ∑ j ∈ s, (x j) ^ 2 := by
    calc
      _ = ∑ j ∈ s, ((x i) ^ 2 - (2 * x i) * x j + (x j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ i ∈ s, ((s.card : ℤ) * (x i) ^ 2 - (2 * x i) * (∑ j ∈ s, x j) + ∑ j ∈ s, (x j) ^ 2) :=
      Finset.sum_congr rfl fun i _ => row i
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
private theorem plane_var {ι : Type*} (s : Finset ι) (x y : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2)) := by
  simp only [Finset.sum_add_distrib]
  rw [coordinate_var, coordinate_var]
  ring
private theorem gcd_filtered (a b bound : ℕ) (ha : 0 < a) (hbound : a ≤ bound) :
    Nat.gcd a b = ∑ d ∈ (Finset.range (bound + 1)).filter (fun d => d ∣ a ∧ d ∣ b),
      Nat.totient d := by
  have h : (Nat.gcd a b).divisors =
      (Finset.range (bound + 1)).filter (fun d => d ∣ a ∧ d ∣ b) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hd, _⟩
      have hda := hd.trans (Nat.gcd_dvd_left a b)
      exact ⟨by have := Nat.le_of_dvd ha hda; omega,
        hda, hd.trans (Nat.gcd_dvd_right a b)⟩
    · rintro ⟨_, hda, hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, (Nat.gcd_pos_of_pos_left b ha).ne'⟩
  rw [← h, Nat.sum_totient]
private theorem divisor_variance {ι : Type*} (s : Finset ι) (label : ι → ℕ) (x y : ι → ℤ)
    (bound : ℕ) (hl : ∀ i ∈ s, 0 < label i ∧ label i ≤ bound) :
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (label i) (label j) : ℤ) *
      ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    ∑ d ∈ Finset.range (bound + 1),
      let t := s.filter (fun i => d ∣ label i)
      (Nat.totient d : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
  let z (i j : ι) : ℤ := (x i - x j) ^ 2 + (y i - y j) ^ 2
  let w (i j : ι) (d : ℕ) : ℤ :=
    if d ∣ label i ∧ d ∣ label j then (Nat.totient d : ℤ) * z i j else 0
  have expand_term (a b : ℕ) (ha : 0 < a) (hbound : a ≤ bound) (zv : ℤ) :
      (Nat.gcd a b : ℤ) * zv = ∑ d ∈ Finset.range (bound + 1),
        if d ∣ a ∧ d ∣ b then (Nat.totient d : ℤ) * zv else 0 := by
    rw [gcd_filtered a b bound ha hbound, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Finset.range (bound + 1), w i j d := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
      exact expand_term _ _ (hl i hi).1 (hl i hi).2 (z i j)
    _ = ∑ i ∈ s, ∑ d ∈ Finset.range (bound + 1), ∑ j ∈ s, w i j d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ Finset.range (bound + 1), ∑ i ∈ s, ∑ j ∈ s, w i j d := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      let t := s.filter (fun i => d ∣ label i)
      calc
        _ = (Nat.totient d : ℤ) * ∑ i ∈ t, ∑ j ∈ t, z i j := by
          simp only [Finset.mul_sum, t, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : d ∣ label i
          · simp only [w, hi, true_and, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by by_cases hj : d ∣ label j <;> simp [hj]
          · simp [w, hi]
        _ = _ := congrArg (fun v : ℤ => (Nat.totient d : ℤ) * v) (plane_var t x y)
private lemma short_moment {ι : Type*} (s : Finset ι) (x y : ι → ℤ) (hs : s.card ≤ 1) :
    (s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2) = 0 := by
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Finset.card_eq_zero.mp h]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
    simp
private lemma W9_eq (i : Fin 81) :
    (∑ d ∈ Finset.range 41, if 1 < 81 / d ∧ d ∣ i.val + 1 then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) else 0) =
    nthD W9 i.val 0 := by
  revert i; decide +kernel
private lemma phi9_eq (d : ℕ) (hd : d ∈ Finset.range 41) :
    nthD phi9 d 0 = (d.totient : ℤ) := by
  revert d hd; decide +kernel
private lemma card_group9 (d : ℕ) (hd : d ∈ Finset.range 82) :
    (univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card = 81 / d := by
  revert d hd; decide +kernel
private lemma sumFN_range_eq_fin {n : ℕ} (f : ℕ → ℤ) :
    sumFN f (List.range n) = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumFN]
  | succ k ih =>
    rw [List.range_succ, sumFN_append, sumFN, sumFN, Int.add_zero, ih, Fin.sum_univ_castSucc]
    rfl
private lemma sumFN_groupList_eq (d : ℕ) (f : ℕ → ℤ) :
    sumFN f (groupList d) =
    ∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), f i.val := by
  have hsub : ∀ (m : ℕ),
      sumFN f ((List.range m).filter (fun i => (i + 1) % d == 0)) =
      sumFN (fun i => if d ∣ i + 1 then f i else 0) (List.range m) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      rw [sumFN_append, sumFN_append, ih]
      by_cases hd : d ∣ k + 1
      · have hmod : ((k + 1) % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        simp [hmod, hd, sumFN]
      · have hmod : ((k + 1) % d == 0) = false := by
          cases hm : ((k + 1) % d == 0)
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)) hd
        simp [hmod, hd, sumFN]
  rw [groupList, hsub 81, sumFN_range_eq_fin, Finset.sum_filter]
private def toBij81 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9) : Bij81 where
  f i := if h : i < 81 then 9 * (q ⟨i, h⟩).1.val + (q ⟨i, h⟩).2.val else 0
  inv s := if h : s < 81 then (q.symm (⟨s / 9, by omega⟩, ⟨s % 9, by omega⟩)).val else 0
  flt i hi := by
    simp only [dif_pos hi]
    have h1 := (q ⟨i, hi⟩).1.isLt; have h2 := (q ⟨i, hi⟩).2.isLt; omega
  invlt s hs := by
    simp only [dif_pos hs]; exact (q.symm _).isLt
  li i hi := by
    simp only [dif_pos hi]
    have h1 := (q ⟨i, hi⟩).1.isLt; have h2 := (q ⟨i, hi⟩).2.isLt
    have hlt : 9 * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val < 81 := by omega
    simp only [dif_pos hlt]
    have hpair : (⟨(9 * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) / 9, by omega⟩,
                  ⟨(9 * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) % 9, by omega⟩) = q ⟨i, hi⟩ := by
      ext <;> dsimp <;> omega
    rw [hpair, Equiv.symm_apply_apply]
  ri s hs := by
    simp only [dif_pos hs]
    have hlt := (q.symm (⟨s / 9, by omega⟩, ⟨s % 9, by omega⟩)).isLt
    simp only [dif_pos hlt, Fin.eta, Equiv.apply_symm_apply]
    omega
private theorem toBij81_apply (q : Fin (9 * 9) ≃ Fin 9 × Fin 9) (i : Fin 81) :
    (toBij81 q).f i.val = 9 * (q i).1.val + (q i).2.val := by
  simp only [toBij81, dif_pos i.isLt, Fin.eta]
private theorem four_val_eq_scoreLHS (q : Fin (9 * 9) ≃ Fin 9 × Fin 9) :
    4 * (OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) : ℤ) =
    scoreLHS (toBij81 q).f := by
  let b := toBij81 q
  have hx : ∀ i : Fin 81, coord (b.f i.val / 9) = 2 * ((q i).1.val : ℤ) - 8 := by
    intro i; unfold coord; have h : b.f i.val = 9 * (q i).1.val + (q i).2.val := toBij81_apply q i
    have h2 := (q i).2.isLt
    have hdiv : b.f i.val / 9 = (q i).1.val := by omega
    rw [hdiv]
  have hy : ∀ i : Fin 81, coord (b.f i.val % 9) = 2 * ((q i).2.val : ℤ) - 8 := by
    intro i; unfold coord; have h : b.f i.val = 9 * (q i).1.val + (q i).2.val := toBij81_apply q i
    have h2 := (q i).2.isLt
    have hmod : b.f i.val % 9 = (q i).2.val := by omega
    rw [hmod]
  let x (i : Fin 81) : ℤ := coord (b.f i.val / 9)
  let y (i : Fin 81) : ℤ := coord (b.f i.val % 9)
  let D (s t : Fin 9 × Fin 9) : ℕ :=
    ((((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2)).toNat
  let raw : ℕ := ∑ s : Fin 9 × Fin 9, ∑ t : Fin 9 × Fin 9,
    Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t
  have hval : OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) = raw / 2 := rfl
  have hraw :
      (∑ i : Fin 81, ∑ j : Fin 81, (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) *
        ((x i - x j) ^ 2 + (y i - y j) ^ 2)) = 4 * (raw : ℤ) := by
    have hre : (raw : ℤ) = ∑ i : Fin 81, ∑ j : Fin 81,
        (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) * (D (q i) (q j) : ℤ) := by
      simp only [raw, Nat.cast_sum, Nat.cast_mul]
      rw [← Equiv.sum_comp q (fun s => ∑ t, (Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) : ℤ) * (D s t : ℤ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp q (fun t => (Nat.gcd ((q.symm (q i)).val + 1) ((q.symm t).val + 1) : ℤ) * (D (q i) t : ℤ))]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : (x i - x j) ^ 2 + (y i - y j) ^ 2 = 4 * (D (q i) (q j) : ℤ) := by
      simp only [x, y, hx, hy, D]
      rw [Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      ring
    rw [hd]; ring
  have hdiv := divisor_variance Finset.univ (fun i : Fin 81 => i.val + 1) x y 81
    (fun i _ => ⟨by omega, by have := i.isLt; omega⟩)
  have hsplit : (∑ d ∈ Finset.range 82,
      let t := univ.filter (fun i : Fin 81 => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
      2 * scoreLHS b.f := by
    have hzero : ∀ d ∈ Finset.range 82, d ∉ Finset.range 41 →
        let t := univ.filter (fun i : Fin 81 => d ∣ i.val + 1)
        (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
          ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) = 0 := by
      intro d hd hgt
      simp only [Finset.mem_range] at hd hgt
      have hcard : (univ.filter (fun i : Fin 81 => d ∣ i.val + 1)).card ≤ 1 := by
        rw [card_group9 d (Finset.mem_range.mpr hd)]
        have : 81 / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        omega
      dsimp only
      rw [short_moment _ x y hcard]; ring
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 41 ≤ 82)) hzero]
    have hterm : ∀ d ∈ Finset.range 41,
        (let t := univ.filter (fun i : Fin 81 => d ∣ i.val + 1)
         (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
           ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
        2 * ((∑ i : Fin 81, (if 1 < 81 / d ∧ d ∣ i.val + 1 then
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (b.f i.val)) -
          penalty9 b.f d) := by
      intro d hd
      by_cases hmany : 1 < 81 / d
      · have hrad : ∀ i : Fin 81, (x i) ^ 2 + (y i) ^ 2 = radCell (b.f i.val) := fun i => by
          simp only [x, y, radCell]; ring
        have hpen : penalty9 b.f d = (d.totient : ℤ) * ((∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), x i) ^ 2 +
            (∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), y i) ^ 2) := by
          simp only [penalty9, if_pos hmany, phi9_eq d hd, sumFN_groupList_eq, x, y]
          ring
        have hsum : (∑ i : Fin 81, (if 1 < 81 / d ∧ d ∣ i.val + 1 then
            (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (b.f i.val)) =
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) *
            (∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), radCell (b.f i.val)) := by
          simp only [hmany, true_and, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
        simp only [hrad, hpen, hsum]; ring
      · have hcard : (univ.filter (fun i : Fin 81 => d ∣ i.val + 1)).card ≤ 1 := by
          rw [card_group9 d (Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))]; omega
        dsimp only
        rw [short_moment _ x y hcard]
        simp [penalty9, hmany]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    unfold scoreLHS
    rw [sumFN_range_eq_fin]
    have hpen_sum : sumFN (penalty9 b.f) (List.range 41) = ∑ d ∈ Finset.range 41, penalty9 b.f d := by
      have go : ∀ (m : ℕ) (f : ℕ → ℤ), sumFN f (List.range m) = ∑ d ∈ Finset.range m, f d := by
        intro m f; induction m with
        | zero => simp [sumFN]
        | succ k ih => rw [List.range_succ, sumFN_append, sumFN, sumFN, Int.add_zero, ih, Finset.sum_range_succ]
      exact go 41 (penalty9 b.f)
    rw [hpen_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, W9_eq i]
  have h2raw : (4 : ℤ) * (raw : ℤ) = 2 * scoreLHS b.f := by rw [← hraw, hdiv, hsplit]
  have hraw_even : 2 ∣ (raw : ℤ) := by
    have h4 : 4 ∣ scoreLHS b.f := by
      have hxe : ∀ i : Fin 81, 2 ∣ x i := fun i => by dsimp only [x]; rw [hx]; exact ⟨(q i).1.val - 4, by ring⟩
      have hye : ∀ i : Fin 81, 2 ∣ y i := fun i => by dsimp only [y]; rw [hy]; exact ⟨(q i).2.val - 4, by ring⟩
      have h8 : 8 ∣ (4 * (raw : ℤ)) := by
        rw [← hraw, hdiv]
        refine Finset.dvd_sum fun d _ => dvd_mul_of_dvd_right ?_ _
        have hsq : ∀ (f : Fin 81 → ℤ), (∀ i, 2 ∣ f i) → ∀ s : Finset (Fin 81), 4 ∣ (∑ i ∈ s, f i) ^ 2 := by
          intro f hf s; obtain ⟨k, hk⟩ : 2 ∣ ∑ i ∈ s, f i := Finset.dvd_sum fun i _ => hf i
          rw [hk]; exact ⟨k * k, by ring⟩
        have h4in : 4 ∣ ((univ.filter (fun i : Fin 81 => d ∣ i.val + 1)).card : ℤ) *
            (∑ i ∈ univ.filter (fun i : Fin 81 => d ∣ i.val + 1), ((x i) ^ 2 + (y i) ^ 2)) -
            ((∑ i ∈ univ.filter (fun i : Fin 81 => d ∣ i.val + 1), x i) ^ 2 +
             (∑ i ∈ univ.filter (fun i : Fin 81 => d ∣ i.val + 1), y i) ^ 2) := by
          refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_add (hsq _ hxe _) (hsq _ hye _))
          refine Finset.dvd_sum fun i _ => dvd_add ?_ ?_
          · obtain ⟨k, hk⟩ := hxe i; rw [hk]; exact ⟨k * k, by ring⟩
          · obtain ⟨k, hk⟩ := hye i; rw [hk]; exact ⟨k * k, by ring⟩
        obtain ⟨k, hk⟩ := h4in; exact ⟨k, by rw [hk]; ring⟩
      obtain ⟨k, hk⟩ := h8; exact ⟨k, by omega⟩
    omega
  obtain ⟨k, hk⟩ := hraw_even
  have h2 : 2 * ((raw / 2 : ℕ) : ℤ) = (raw : ℤ) := by
    exact_mod_cast (by omega : 2 * (raw / 2) = raw)
  dsimp only [b] at h2raw
  rw [hval]
  omega

private def c36_pins : List (Nat × Nat) := [(59,0),(71,80),(79,8)]
private def c36_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,514,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def c36_rows1 : List Int := [169451,174571,176427,181547,178027,193067,178347,184697,175659,196267,146987,220552,148907,195148,207531,208029,141803,226859,148779,213667,204523,197035,143979,241048,188075,200555,207019,227971,134251,240439,137899,222973,207147,194667,216363,244639,147499,201771,206891,206370,169451,245195,169451,215531,232107,174294,169451,249606,178347,225067,183339,219499,169451,245878,193707,241493,189483,168491,169451,459776,169451,171435,230763,223948,195691,247094,169451,214187,185046,250699,169451,441344,169451,184491,234923,222251,195563,250550,169451,410624,207979]
private def c36_cols1 : List Int := [0,0,-51243,-77771,-85675,-77771,-51243,0,0,0,-68715,-108363,-128747,-134795,-128747,-108363,-68715,0,-50997,-108363,-140331,-154827,-159083,-154827,-140331,-108363,-51243,-77771,-128747,-154827,-164267,-166859,-164267,-154827,-128747,-77771,-85675,-134795,-159083,-166859,-169451,-166859,-159083,-134795,-85675,-77771,-128747,-154827,-164267,-166859,-164267,-154827,-128747,-77771,-51243,-108363,-140331,-154827,-159083,-154827,-140331,-108363,-51243,0,-68715,-108363,-128747,-134795,-128747,-108363,-68715,0,80896,0,-51243,-77771,-85675,-77771,-50997,0,0]
set_option maxRecDepth 200000 in
private def c36_bands1 : List Band1 := [⟨8,32,-64,-48,[7,15,23,31,39,47,55,63],[71,79],[[0,4096,3808,4179,3891,4179,3808,4096,0],[192,0,274,82,357,151,439,233,521],[6503,6141,6025,2112,0,1993,6290,6791,5250],[965,1006,613,1088,0,1171,864,1253,1294],[0,9696,12821,12862,16958,23294,33406,39730,40370],[18850,17840,11643,3693,0,3593,12361,19138,19179],[6882,6923,6964,2731,0,2649,7129,6882,7211],[50,91,45,173,0,256,297,338,379]],[[0,4192,3282,4274,3890,4274,3282,4192,0],[82,0,165,123,247,123,329,137,411],[6887,6315,6887,2551,0,2240,6729,7175,6128],[965,1006,407,1088,0,1171,979,1253,1294],[16716,16757,9472,5280,4233,46,3310,4192,0],[17579,17328,11182,3534,0,3506,11547,17867,16903],[6361,6155,6443,2731,0,2690,6608,6361,6690],[5,46,0,128,83,211,252,293,334]],[[0],[0,4096,3808,4179,3891,4179,3808,4096,0],[192,4288,4096,4371,4179,4453,4261,4536,4330,4618,4412,4700,4412,4700,4329,4617,521],[6695,10791,10599,10874,10682,10956,10764,11039,11079,11121,11162,11203,11244,11203,11327,11121,11409,11203,11491,11203,11491,11120,11408,9867,5771],[7660,11756,11797,11839,11880,11921,11962,12004,12045,12086,12127,12168,12210,12250,12292,12333,12374,12415,12456,12498,12538,12580,12621,12662,12703,12744,12785,12744,12785,12661,12702,11161,7065],[7660,17356,21452,24577,24618,30954,41066,47390,51486,52126,52167,52209,52250,52291,52332,52374,52415,52456,52497,52538,52580,52620,52662,52703,52744,52785,52826,52868,52908,52950,52991,53032,53073,53114,53155,53114,53155,53031,53072,51531,47435],[26510,36206,40302,43427,43468,49804,59916,66240,70336,70976,71017,71059,71100,71141,71182,71224,71265,71306,71347,71388,71430,71470,71512,71553,71594,71635,71676,71718,71759,71800,71841,71882,71923,71964,72006,72047,72088,72129,72170,72211,72252,72293,72334,72293,72334,72210,72251,70710,66614],[33392,43088,47184,50309,50350,56686,66798,73122,77218,77858,77899,77941,77982,78023,78064,78106,78147,78188,78229,78270,78312,78353,78394,78435,78476,78517,78559,78600,78641,78682,78723,78764,78805,78847,78888,78929,78970,79011,79052,79093,79135,79176,79217,79258,79299,79340,79381,79422,79463,79504,79545,79504,79545,79421,79462,77921,73825],[33442,43138,47234,50359,50400,56736,66848,73172,77268,77908,77949,77991,78032,78073,78114,78156,78197,78238,78279,78320,78362,78403,78444,78485,78526,78568,78609,78650,78691,78732,78773,78815,78856,78897,78938,78979,79020,79061,79103,79144,79185,79226,79267,79308,79349,79391,79432,79473,79514,79555,79596,79637,79678,79719,79760,79801,79842,79883,79924,79883,79924,79800,79841,78300,74204]],[[0],[0,4192,3282,4274,3890,4274,3282,4192,0],[82,4274,4192,4357,4315,4439,4397,4521,4397,4603,4411,4685,4411,4685,4329,4603,411],[6969,11161,11079,11244,11202,11326,11284,11408,11449,11490,11532,11572,11614,11572,11696,11572,11778,11586,11860,11586,11860,11504,11778,10731,6539],[7934,12126,12167,12209,12250,12291,12332,12373,12415,12455,12497,12538,12579,12620,12661,12703,12743,12785,12826,12867,12908,12949,12990,13031,13072,13113,13154,13113,13154,13031,13072,12025,7833],[24650,28842,28883,28925,28966,29007,29048,29089,29131,29172,29213,29254,29295,29336,29377,29419,29460,29501,29542,29583,29624,29665,29706,29747,29788,29829,29870,29911,29870,29911,29788,29829,28782,24590,17305,17346,17223,17264,16217,12025,7833],[42229,46421,46462,46504,46545,46586,46627,46668,46710,46751,46792,46833,46874,46915,46956,46998,47039,47080,47121,47162,47203,47244,47286,47327,47368,47409,47450,47491,47532,47573,47614,47655,47696,47737,47778,47737,47778,47655,47696,46732,45685,41493,35213,35090,35131,34167,33120,28928,24736],[48590,52782,52823,52865,52906,52947,52988,53029,53071,53112,53153,53194,53235,53276,53318,53359,53400,53441,53482,53523,53564,53606,53647,53688,53729,53770,53811,53852,53894,53935,53976,54017,54058,54099,54140,54181,54222,54263,54304,54345,54386,54427,54468,54427,54468,54345,54386,53422,52375,48183,41903,41780,41821,40857,39810,35618,31426],[48595,52787,52828,52870,52911,52952,52993,53034,53076,53117,53158,53199,53240,53282,53323,53364,53405,53446,53487,53529,53570,53611,53652,53693,53734,53775,53817,53858,53899,53940,53981,54022,54063,54105,54146,54187,54228,54269,54310,54351,54392,54433,54474,54515,54556,54597,54638,54679,54720,54761,54802,54761,54802,54679,54720,53756,52709,48517,42237,42114,42155,41191,40144,35952,31760]],78856,53734⟩,⟨9,48,-56,-56,[8,17,26,35,44,53,62,80],[71],[[0,6784,6784,6784,6784,6784,6784,6784,0],[1280,1280,1280,832,0,1216,1280,1280,1280],[960,960,0,960,960,960,0,960,960],[15122,11625,15122,8583,0,713,5522,8583,4080],[3072,2304,3072,1728,0,1728,3072,2304,3072],[9013,9013,7744,2816,0,2816,7744,9013,9013],[2048,1856,2048,1024,0,1024,2048,1856,2048],[192,0,0,192,192,192,0,0,192]],[[0,6784,6272,6784,6784,6784,6272,6784,0],[1280,1280,1280,832,0,1216,1280,1280,1280],[960,960,0,960,960,960,128,960,960],[14976,14048,14976,9077,0,1088,6016,9077,7280],[3072,3072,3072,1728,0,1728,3072,3072,3072],[9013,9013,7744,2816,0,2816,7616,9013,9013],[2048,320,2048,1024,0,1024,2048,768,2048],[768,0,576,768,768,768,576,0,768]],[[0],[0,6784,6784,6784,6784,6784,6784,6784,0],[1280,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,1280],[2240,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,2240],[17362,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,24146,17607,17607,17607,17607,17607,13104,6320],[20434,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,27218,20679,20679,20679,20679,20679,16176,9392],[29447,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,36231,29692,29692,29692,29692,29692,25189,18405],[31495,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,38279,31740,31740,31740,31740,31740,27237,20453],[31687,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,38471,31932,31932,31932,31932,31932,27429,20645]],[[0],[0,6784,6272,6784,6784,6784,6272,6784,0],[1280,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,1280],[2240,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,2240],[17216,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,24000,18101,18101,18101,18101,18101,16304,9520],[20288,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,27072,21173,21173,21173,21173,21173,19376,12592],[29301,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,36085,30186,30186,30186,30186,30186,28389,21605],[31349,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,38133,32234,32234,32234,32234,32234,30437,23653],[32117,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,38901,33002,33002,33002,33002,33002,31205,24421]],38471,38901⟩,⟨10,32,-64,-48,[9,19,29,39,49,69],[59,79],[[0,1856,1856,1408,512,1408,1856,1856,0],[0,1856,6592,8448,9024,12160,14656,14144,14656],[3188,7924,5632,1344,0,109,9005,14754,14754],[0,1856,1952,2478,2478,4334,6190,8686,8782],[1376,1376,800,1376,0,1376,800,1376,1376],[15413,15413,10624,3840,0,3840,10624,15413,15413]],[[0,512,512,64,512,512,512,512,0],[0,512,2560,3072,3008,5120,6857,6857,6857],[5237,7285,5632,832,0,4928,12405,18154,18154],[9673,9673,9673,5019,0,4507,4507,3995,724],[1376,1376,800,1376,0,1376,800,1376,1376],[15797,15797,10624,3840,0,3840,10624,15797,15797]],[[0],[0,1856,1856,1408,512,1408,1856,1856,0],[0,1856,6592,8448,10304,12160,14656,16512,16512,16512,16512,16064,16512,16512,16512,16512,14656],[3188,7924,9780,14516,16372,18228,20084,22580,24436,24436,24436,25058,26914,29410,31266,31266,31266,31266,31266,31266,31266,31266,31266,31266,29410],[3188,7924,9780,14516,16372,18228,20084,22580,24436,26292,26388,26914,26914,29410,31266,33122,33218,33744,33744,35600,38096,39952,40048,40048,40048,40048,40048,40048,40048,40048,40048,40048,38192],[4564,9300,11156,15892,17748,19604,21460,23956,25812,27668,27764,28290,28290,30786,32642,34498,34594,35120,35120,36976,39472,41328,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,41424,39568],[19977,24713,26569,31305,33161,35017,36873,39369,41225,43081,43177,43703,43703,46199,48055,49911,50007,50533,50533,52389,54885,56741,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,56837,54981]],[[0],[0,512,512,64,512,512,512,512,0],[0,512,2560,3072,3584,5120,6857,7369,7369,7369,7369,7369,7369,7369,7369,7369,6857],[5237,7285,7797,9845,10357,10869,12405,18154,18666,20714,21226,21738,23274,25011,25523,25523,25523,25523,25523,25523,25523,25523,25523,25523,25011],[14910,16958,17470,19518,20030,20542,22078,27827,28339,30387,30899,31411,32947,34684,35196,35196,35196,35196,35196,35196,35196,35196,35196,35196,35196,35196,34684,30030,30030,30030,29518,29006,25735],[16286,18334,18846,20894,21406,21918,23454,29203,29715,31763,32275,32787,34323,36060,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36572,36060,31406,31406,31406,30894,30382,27111],[32083,34131,34643,36691,37203,37715,39251,45000,45512,47560,48072,48584,50120,51857,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,52369,51857,47203,47203,47203,46691,46179,42908]],56837,52369⟩,⟨11,80,-56,-56,[10,21,32,43,54,65,76],[],[[0,15296,16000,16000,16000,16000,16000,15296,0],[0,1152,1152,640,1152,640,1152,1152,0],[0,704,512,704,128,704,512,704,0],[1792,448,0,1792,1344,1792,0,448,1792],[0,2048,2048,1792,2048,1792,2048,2048,0],[7733,7733,6656,2048,0,2048,6656,7733,7733],[0,1536,1536,1088,1216,1088,1536,1536,0]],[[0,15296,16000,16000,16000,16000,16000,15296,0],[0,1152,1152,640,1152,640,1152,1152,0],[0,704,512,704,128,704,512,704,0],[1792,1792,0,1792,1344,1792,0,1792,1792],[0,2048,2048,1792,2048,1792,2048,2048,0],[7733,7733,6656,2048,0,2048,6656,7733,7733],[0,1536,1536,1088,1216,1088,1536,1536,0]],[[0],[0,15296,16000,16000,16000,16000,16000,15296,0],[0,15296,16448,17152,17152,17152,17152,17152,17152,17152,17152,17152,17152,17152,16448,15296,0],[0,15296,16448,17152,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17152,16448,15296,0],[1792,17088,18240,18944,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,18944,18240,17088,1792],[1792,17088,19136,20288,20992,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,20992,20288,19136,17088,1792],[9525,24821,26869,28021,28725,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,28725,28021,26869,24821,9525],[9525,24821,26869,28405,29557,30261,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30261,29557,28405,26869,24821,9525]],[[0],[0,15296,16000,16000,16000,16000,16000,15296,0],[0,15296,16448,17152,17152,17152,17152,17152,17152,17152,17152,17152,17152,17152,16448,15296,0],[0,15296,16448,17152,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17856,17152,16448,15296,0],[1792,17088,18240,18944,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,19648,18944,18240,17088,1792],[1792,17088,19136,20288,20992,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,21696,20992,20288,19136,17088,1792],[9525,24821,26869,28021,28725,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,29429,28725,28021,26869,24821,9525],[9525,24821,26869,28405,29557,30261,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30965,30261,29557,28405,26869,24821,9525]],30965,30965⟩,⟨12,32,-32,-32,[11,23,35,47],[59,71],[[292,183,0,1088,567,1088,0,183,45],[3867,3346,2587,1947,1179,1042,521,137,0],[4550,4029,3645,0,2246,1725,1204,820,683],[3867,3346,2450,1810,1426,905,521,137,0]],[[293,622,247,1335,759,1335,0,622,293],[4754,3419,2219,1755,1426,1042,713,384,0],[5191,4615,4533,0,2741,1845,1205,821,492],[4754,3858,2962,2066,1426,1042,713,384,0]],[[0],[292,183,0,1088,567,1088,0,183,45],[4159,4050,3867,4955,4434,4955,4434,4050,3912,3391,2632,1992,1225,1088,566,183,45],[8709,8600,8417,9505,8984,9505,8984,8600,8462,7941,7557,7036,6277,5638,5117,4733,4595,4074,3690,2675,2291,1771,1249,866,728],[12576,12467,12284,13372,12851,13372,12851,12467,12329,11808,11424,10903,10382,9623,8984,8600,8462,7941,7557,7036,6277,5638,5117,4733,4595,4074,3690,2675,2291,1771,1249,866,728]],[[0],[293,622,247,1335,759,1335,0,622,293],[5047,5376,5001,6089,5513,6089,4754,5376,5047,3712,2512,2048,1719,1335,1006,677,293],[10238,10567,10192,11280,10704,11280,10704,10622,10238,9909,9580,8245,7788,6892,6252,5868,5539,5210,4826,3418,3034,2138,1498,1169,785],[14992,15321,14946,16034,15458,16034,15458,15376,14992,14663,14334,13438,12542,11646,11006,10622,10293,9964,9580,8684,7788,6892,6252,5923,5594,5210,4826,3418,3034,2138,1553,1169,785]],8472,10494⟩,⟨13,96,-48,-48,[12,25,38,51,64,77],[],[[0,14848,15296,15104,15104,15104,15296,14848,0],[256,576,576,0,576,0,576,576,256],[3200,3520,2816,2560,0,2560,2816,3520,3200],[1088,1088,0,1088,384,1088,0,1088,1088],[0,1472,1472,1024,1088,1088,1472,1472,0],[9077,9077,6656,2368,0,2368,7925,9077,9077]],[[0,14848,15296,15104,15104,15104,15296,14848,0],[256,576,576,0,576,0,576,576,256],[3200,3648,2816,2560,0,2560,2816,3648,3200],[1984,0,896,1984,1280,1984,896,0,1984],[0,1472,1472,1024,1088,1088,1472,1472,0],[9845,9845,7424,2368,0,2368,7424,9845,9845]],[[0],[0,14848,15296,15104,15104,15104,15296,14848,0],[256,15104,15552,15872,15872,15680,15872,15872,15872,15872,15872,15680,15872,15872,15552,15104,256],[3456,18304,18752,19072,19392,19392,19200,19392,19392,19392,19392,19392,19200,19392,19392,19392,19392,19392,19200,19392,19392,19072,18752,18304,3456],[4544,19392,19840,20160,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20160,19840,19392,4544],[4544,19392,20864,21312,21632,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21952,21632,21312,20864,19392,4544],[13621,28469,29941,30389,30709,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,31029,30709,30389,29941,28469,13621]],[[0],[0,14848,15296,15104,15104,15104,15296,14848,0],[256,15104,15552,15872,15872,15680,15872,15872,15872,15872,15872,15680,15872,15872,15552,15104,256],[3456,18304,18752,19200,19520,19520,19328,19520,19520,19520,19520,19520,19328,19520,19520,19520,19520,19520,19328,19520,19520,19200,18752,18304,3456],[5440,20288,20736,21184,21504,21504,21312,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21504,21312,21504,21504,21184,20736,20288,5440],[5440,20288,21760,22208,22656,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22976,22656,22208,21760,20288,5440],[15285,30133,31605,32053,32501,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32821,32501,32053,31605,30133,15285]],31029,32821⟩,⟨14,48,-40,-40,[13,27,41,55,69],[],[[0,1693,1673,1225,1632,1225,1673,1693,0],[768,583,809,747,0,747,768,789,809],[8736,8757,7424,3072,0,2368,7424,8757,8736],[254,234,213,21,0,62,254,234,213],[1707,1728,768,192,0,192,768,1728,1707]],[[0,1815,1794,1346,1632,1387,1794,1815,0],[1289,1003,1330,704,0,704,1289,1044,1330],[8736,8757,7872,2816,0,2368,7424,8757,8736],[254,234,213,21,0,62,254,234,213],[1324,1344,768,192,0,192,768,1344,1324]],[[0],[0,1693,1673,1225,1632,1225,1673,1693,0],[768,2461,2441,2502,2482,2420,2441,2461,2482,2502,2482,2421,2441,2462,2482,2502,809],[9504,11197,11218,11238,11259,11239,11177,11198,11218,11239,11259,11239,11218,11198,11219,11239,11259,11239,11218,11198,11219,11239,11259,11238,9545],[9758,11451,11472,11492,11513,11493,11473,11452,11472,11493,11513,11493,11473,11452,11473,11493,11513,11493,11473,11452,11473,11493,11513,11493,11473,11452,11473,11493,11513,11493,11472,11451,9758],[11465,13158,13179,13200,13220,13241,13221,13201,13180,13200,13221,13241,13221,13201,13180,13201,13221,13241,13221,13201,13180,13201,13221,13241,13221,13201,13180,13201,13221,13241,13221,13201,13180,13201,13221,13241,13221,13200,13179,13158,11465]],[[0],[0,1815,1794,1346,1632,1387,1794,1815,0],[1289,3104,3083,3145,3124,2676,3083,3104,3124,3145,3124,2676,3083,3104,3124,3145,1330],[10025,11840,11861,11881,11902,11881,11819,11840,11861,11881,11902,11881,11860,11840,11861,11881,11902,11881,11860,11840,11861,11881,11902,11881,10066],[10279,12094,12115,12135,12156,12136,12115,12094,12115,12135,12156,12136,12115,12094,12115,12135,12156,12136,12115,12094,12115,12135,12156,12136,12115,12094,12115,12135,12156,12136,12115,12094,10279],[11603,13418,13439,13459,13480,13500,13480,13459,13439,13459,13480,13500,13480,13460,13439,13459,13480,13500,13480,13460,13439,13459,13480,13500,13480,13460,13439,13459,13480,13500,13480,13460,13439,13459,13479,13500,13480,13460,13439,13418,11603]],13180,13439⟩,⟨15,64,-40,-40,[14,29,44,74],[59],[[256,0,256,0,256,0,256,0,256],[256,0,256,0,256,5330,5074,5330,5074],[256,0,256,0,256,0,256,0,256],[2560,2304,2560,1024,0,1024,2560,2304,2560]],[[256,0,256,0,256,0,256,0,256],[0,2304,2048,2304,2048,2304,3467,3723,3467],[256,0,256,0,256,0,256,0,256],[2560,1984,2560,1024,0,1024,2560,2304,2560]],[[0],[256,0,256,0,256,0,256,0,256],[512,256,512,256,512,5586,5330,5586,5330,5586,5330,5586,5330,5586,5330,5586,5330],[768,512,768,512,768,5842,5586,5842,5586,5842,5586,5842,5586,5842,5586,5842,5586,5842,5586,5842,5586,5842,5586,5842,5586],[3328,3072,3328,3072,3328,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146,8402,8146]],[[0],[256,0,256,0,256,0,256,0,256],[256,2560,2304,2560,2304,2560,3723,3979,3723,3979,3723,3979,3723,3979,3723,3979,3723],[512,2816,2560,2816,2560,2816,3979,4235,3979,4235,3979,4235,3979,4235,3979,4235,3979,4235,3979,4235,3979,4235,3979,4235,3979],[3072,5376,5120,5376,5120,5376,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539,6795,6539]],8146,6539⟩,⟨16,64,-40,-24,[15,31,47,63],[79],[[517,261,165,275,192,206,0,28,188],[394,138,202,325,69,133,51,0,64],[516,260,324,274,192,256,0,123,187],[393,137,201,325,69,133,50,0,64]],[[407,151,165,14,83,14,0,14,78],[407,261,325,338,82,256,0,14,188],[407,151,165,69,83,96,0,14,78],[393,246,260,324,68,242,256,0,173]],[[0],[517,261,165,275,192,206,0,28,188],[911,655,719,842,586,650,600,517,582,326,390,513,257,321,239,188,252],[1427,1171,1235,1358,1103,1167,1116,1034,1098,874,965,1029,774,838,787,705,769,513,636,700,444,508,426,375,439],[1820,1564,1628,1752,1496,1560,1683,1428,1492,1441,1359,1423,1199,1290,1354,1099,1163,1112,1030,1094,838,961,1025,769,833,751,700,764,508,572,490,439,503]],[[0],[407,151,165,14,83,14,0,14,78],[814,668,732,745,490,663,408,421,595,339,403,416,271,334,188,202,266],[1221,1075,1139,1152,897,1070,815,828,1002,746,810,823,678,741,595,609,673,417,481,494,349,412,266,280,344],[1614,1468,1532,1545,1399,1463,1477,1381,1395,1408,1312,1326,1071,1244,1258,1052,1175,1079,983,997,851,915,929,782,846,750,654,668,522,586,600,453,517]],838,1071⟩,⟨17,128,-32,-32,[16,33,50,67],[],[[0,16640,18112,18112,18112,18112,18112,16640,0],[0,1216,1216,1216,1216,1216,1216,1216,0],[0,4544,4544,4544,4224,4544,4544,4544,0],[512,512,0,512,512,512,0,512,512]],[[0,16640,18112,18112,18112,18112,18112,16640,0],[0,1216,1216,1216,1216,1216,1152,1216,0],[0,4544,3392,4544,4224,4544,3392,4544,0],[1344,1024,64,1344,1344,1344,0,960,1344]],[[0],[0,16640,18112,18112,18112,18112,18112,16640,0],[0,16640,18112,19328,19328,19328,19328,19328,19328,19328,19328,19328,19328,19328,18112,16640,0],[0,16640,21184,22656,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,22656,21184,16640,0],[512,17152,21696,23168,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,24384,23168,21696,17152,512]],[[0],[0,16640,18112,18112,18112,18112,18112,16640,0],[0,16640,18112,19328,19328,19328,19328,19328,19328,19328,19328,19328,19328,19328,18112,16640,0],[0,16640,21184,22656,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,23872,22656,21184,16640,0],[1344,17984,22528,24000,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,25216,24000,22528,17984,1344]],24384,25216⟩,⟨18,48,-16,-16,[17,35,53],[71],[[192,0,192,384,192,0,192,0,192],[384,192,384,192,0,192,384,192,384],[192,384,192,0,192,0,192,384,192]],[[192,0,192,384,192,0,192,0,192],[384,192,384,192,0,192,384,192,384],[192,384,192,0,192,0,192,384,192]],[[0],[192,0,192,384,192,0,192,0,192],[576,384,576,768,576,768,576,384,576,768,576,768,576,384,576,384,576],[768,960,768,960,1152,960,1152,960,768,960,1152,960,1152,960,768,960,1152,960,1152,960,768,960,768,960,768]],[[0],[192,0,192,384,192,0,192,0,192],[576,384,576,768,576,768,576,384,576,768,576,768,576,384,576,384,576],[768,960,768,960,1152,960,1152,960,768,960,1152,960,1152,960,768,960,1152,960,1152,960,768,960,768,960,768]],768,768⟩,⟨19,144,-32,-32,[18,37,56,75],[],[[0,14848,15360,15168,15232,15168,15360,14848,0],[0,128,0,0,0,0,0,128,0],[0,2752,2240,2752,2176,2752,2240,2752,0],[0,128,0,128,0,128,0,128,0]],[[0,14848,15360,15168,15232,15168,15360,14848,0],[0,128,0,0,0,0,0,128,0],[0,2752,2240,2752,2176,2752,2240,2752,0],[0,128,0,128,0,128,0,128,0]],[[0],[0,14848,15360,15168,15232,15168,15360,14848,0],[0,14848,15360,15488,15360,15360,15360,15488,15360,15488,15360,15360,15360,15488,15360,14848,0],[0,14848,17600,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,17600,14848,0],[0,14848,17600,18112,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18112,17600,14848,0]],[[0],[0,14848,15360,15168,15232,15168,15360,14848,0],[0,14848,15360,15488,15360,15360,15360,15488,15360,15488,15360,15360,15360,15488,15360,14848,0],[0,14848,17600,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,18240,18112,17600,14848,0],[0,14848,17600,18112,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18368,18240,18112,17600,14848,0]],18240,18240⟩,⟨20,64,-32,-16,[19,39],[59,79],[[16384,12544,9216,6016,4096,2304,1024,256,0],[16384,12544,9216,6400,3264,2304,1024,256,0]],[[6857,6601,5321,3593,2313,1545,777,256,0],[6857,6336,5568,3840,2560,1280,512,256,0]],[[0],[16384,12544,9216,6016,4096,2304,1024,256,0],[32768,28928,25600,22784,20480,18688,17408,16640,16384,12544,9216,6400,4096,2304,1024,256,0]],[[0],[6857,6601,5321,3593,2313,1545,777,256,0],[13714,13458,12937,12169,10889,9161,7881,7113,6857,6601,5568,3840,2560,1545,777,256,0]],0,6857⟩,⟨21,96,-24,-24,[20,41,62],[],[[2176,1792,640,0,320,0,640,1792,2176],[2176,1792,1088,0,320,704,1088,1792,2176],[1856,1472,768,384,0,384,768,1472,1856]],[[2176,1792,640,0,320,0,640,1792,2176],[1920,1536,384,0,64,448,832,1536,1920],[1856,1920,768,384,0,384,768,1472,1856]],[[0],[2176,1792,640,0,320,0,640,1792,2176],[4352,3968,3584,2880,2496,2880,3264,3968,4352,3968,3264,2176,2496,2880,3584,3968,4352],[6208,5824,5440,5056,4352,4736,5120,5824,6208,5824,5440,4736,4352,4736,5440,5824,6208,5824,5120,4736,4352,5056,5440,5824,6208]],[[0],[2176,1792,640,0,320,0,640,1792,2176],[4096,3712,3328,2176,2240,2624,3008,3712,4096,3712,2560,2176,2240,2624,3328,3712,4096],[5952,6016,5632,5248,4096,4480,4864,5568,5952,6016,5632,4480,4096,4480,5184,5568,5952,6016,4864,4480,4096,4800,5184,5568,5952]],4352,4096⟩,⟨22,80,-24,-24,[21,43,65],[],[[640,640,320,0,0,0,320,640,640],[640,640,320,0,0,0,320,640,640],[1600,1600,1280,320,0,320,1280,1600,1600]],[[640,640,320,0,0,0,320,640,640],[640,640,320,0,0,0,320,640,640],[1600,1600,1280,320,0,320,1280,1600,1600]],[[0],[640,640,320,0,0,0,320,640,640],[1280,1280,1280,960,640,640,960,1280,1280,1280,960,640,640,960,1280,1280,1280],[2880,2880,2880,2880,2560,2240,2560,2880,2880,2880,2880,2560,2240,2560,2880,2880,2880,2880,2560,2240,2560,2880,2880,2880,2880]],[[0],[640,640,320,0,0,0,320,640,640],[1280,1280,1280,960,640,640,960,1280,1280,1280,960,640,640,960,1280,1280,1280],[2880,2880,2880,2880,2560,2240,2560,2880,2880,2880,2880,2560,2240,2560,2880,2880,2880,2880,2560,2240,2560,2880,2880,2880,2880]],2240,2240⟩,⟨23,176,-24,-24,[22,45,68],[],[[0,16192,17131,17237,16960,17237,17131,16192,0],[0,7232,6955,7061,7125,7061,6955,7232,0],[0,4096,3819,3925,3541,3925,3819,4096,0]],[[0,16192,17131,17238,16960,17238,17131,16192,0],[0,7232,6955,7061,7125,7061,6955,7232,0],[0,4096,2922,3925,3541,3925,3392,4096,0]],[[0],[0,16192,17131,17237,16960,17237,17131,16192,0],[0,16192,23424,24363,24469,24192,24469,24363,24298,24363,24469,24192,24469,24363,23424,16192,0],[0,16192,23424,27520,28459,28565,28288,28565,28459,28394,28459,28565,28288,28565,28459,28394,28459,28565,28288,28565,28459,27520,23424,16192,0]],[[0],[0,16192,17131,17238,16960,17238,17131,16192,0],[0,16192,23424,24363,24470,24193,24470,24363,24299,24363,24470,24193,24470,24363,23424,16192,0],[0,16192,23424,27520,28459,28566,28289,28566,28459,28395,28459,28566,28289,28566,28459,28395,28459,28566,28289,28566,28459,27520,23424,16192,0]],28288,28289⟩,⟨24,64,-8,-8,[23,47],[71],[[256,1024,256,0,256,1024,2304,3584,5376],[0,1280,512,256,512,1280,2048,3328,5120]],[[0,1792,1024,768,1024,1792,2688,3968,5760],[128,1024,256,0,256,1024,2304,4096,5888]],[[0],[256,1024,256,0,256,1024,2304,3584,5376],[256,1536,2304,1536,1280,1536,2304,3584,5376,6656,5888,5632,5888,6656,7424,8704,10496]],[[0],[0,1792,1024,768,1024,1792,2688,3968,5760],[128,1920,2816,2048,1792,2048,2816,4096,5888,7680,6912,6656,6912,7680,8576,9856,11648]],1280,1792⟩,⟨25,160,-24,-24,[24,49,74],[],[[0,3296,2656,3072,2560,3072,2656,3296,0],[640,224,640,0,416,0,640,224,640],[1280,864,1280,640,0,640,1280,864,1280]],[[0,3200,2560,2976,2560,2976,2272,3200,0],[640,224,640,0,416,0,640,224,640],[1280,864,1280,640,0,640,1280,864,1280]],[[0],[0,3296,2656,3072,2560,3072,2656,3296,0],[640,3936,3520,3936,3296,3712,3296,3936,3520,3936,3296,3712,3296,3936,3520,3936,640],[1920,5216,4800,5216,4800,5216,4576,5216,4800,5216,4800,5216,4576,5216,4800,5216,4800,5216,4576,5216,4800,5216,4800,5216,1920]],[[0],[0,3200,2560,2976,2560,2976,2272,3200,0],[640,3840,3424,3840,3200,3616,3200,3840,3424,3840,3200,3616,3200,3840,3424,3840,640],[1920,5120,4704,5120,4704,5120,4480,5120,4704,5120,4704,5120,4480,5120,4704,5120,4704,5120,4480,5120,4704,5120,4704,5120,1920]],4576,4480⟩,⟨26,96,-24,-24,[25,51,77],[],[[1536,1536,384,0,0,0,384,1536,1536],[1536,1536,384,0,0,0,384,1536,1536],[2688,2688,1536,384,0,384,267,2688,2688]],[[1536,1536,384,0,0,0,384,1536,1536],[1536,1536,384,0,0,0,384,1536,1536],[1920,1920,768,384,0,384,768,1920,1920]],[[0],[1536,1536,384,0,0,0,384,1536,1536],[3072,3072,3072,1920,1536,1536,1920,3072,3072,3072,1920,1536,1536,1920,3072,3072,3072],[5760,5760,5760,5760,4608,4224,4608,5760,5760,5760,5760,4608,4224,4608,5760,5760,5760,5760,4608,4224,4608,5760,5760,5760,5760]],[[0],[1536,1536,384,0,0,0,384,1536,1536],[3072,3072,3072,1920,1536,1536,1920,3072,3072,3072,1920,1536,1536,1920,3072,3072,3072],[4992,4992,4992,4992,3840,3456,3840,4992,4992,4992,4992,3840,3456,3840,4992,4992,4992,4992,3840,3456,3840,4992,4992,4992,4992]],4224,3456⟩,⟨27,144,-24,-24,[26,53,80],[],[[1024,896,576,0,128,0,576,896,1024],[896,1024,448,128,0,128,448,1024,896],[1024,448,576,0,128,0,576,448,1024]],[[1024,896,576,0,128,0,448,896,1024],[896,1024,448,128,0,128,576,1024,896],[1024,896,448,0,128,0,448,896,1024]],[[0],[1024,896,576,0,128,0,576,896,1024],[1920,2048,1920,1600,1024,1152,1472,2048,1920,2048,1472,1152,1024,1600,1920,2048,1920],[2944,3072,2944,2624,2496,2176,2496,3072,2944,3072,2944,2624,2048,2624,2944,3072,2944,3072,2496,2176,2496,2624,2944,3072,2944]],[[0],[1024,896,576,0,128,0,448,896,1024],[1920,2048,1920,1600,1024,1152,1600,2048,1920,2048,1472,1152,1024,1472,1920,2048,1920],[2944,3072,2944,2816,2496,2176,2624,3072,2944,3072,2944,2624,2048,2496,2944,3072,2944,3072,2496,2176,2368,2816,2944,3072,2944]],2048,2048⟩,⟨28,96,-16,-16,[27,55],[],[[288,590,974,590,247,631,1015,384,0],[1015,384,0,384,768,425,41,425,727]],[[41,425,973,1152,768,1152,768,384,0],[1152,768,384,0,384,0,179,563,1111]],[[0],[288,590,974,590,247,631,1015,384,0],[1303,1605,1989,1605,1262,1646,2030,1399,1015,1399,1783,1440,1056,1440,1742,1111,727]],[[0],[41,425,973,1152,768,1152,768,384,0],[1193,1577,2125,2304,1920,2304,1920,1536,1152,1536,2084,2263,1879,2263,1879,1495,1111]],1015,1152⟩,⟨29,224,-16,-16,[28,57],[],[[0,19904,20800,21696,21568,21696,20800,19904,0],[0,9472,8576,7680,7808,7680,8576,9472,0]],[[20800,19904,20800,21696,21568,21696,20800,19904,0],[0,9472,8576,7680,7808,7680,8576,9472,8576]],[[0],[0,19904,20800,21696,21568,21696,20800,19904,0],[0,19904,29376,30272,31168,31040,31168,30272,29376,30272,31168,31040,31168,30272,29376,19904,0]],[[0],[20800,19904,20800,21696,21568,21696,20800,19904,0],[20800,30272,29376,30272,31168,31040,31168,30272,29376,30272,31168,31040,31168,30272,29376,28480,8576]],29376,29376⟩,⟨30,64,-16,-16,[29],[59],[[16384,12544,9216,6400,4096,2304,1024,256,0]],[[16384,12544,9216,6400,4096,2304,1024,256,0]],[[0],[16384,12544,9216,6400,4096,2304,1024,256,0]],[[0],[16384,12544,9216,6400,4096,2304,1024,256,0]],0,0⟩,⟨31,240,-16,-16,[30,61],[],[[0,18304,19264,20224,19968,20224,19264,18304,0],[0,8576,7616,6656,6912,6656,7616,8576,9536]],[[19264,18304,19264,20224,19968,20224,19264,18304,0],[0,8576,7616,6656,6912,6656,7616,8576,7616]],[[0],[0,18304,19264,20224,19968,20224,19264,18304,0],[0,18304,26880,27840,28800,28544,28800,27840,26880,27840,28800,29760,29504,29760,28800,27840,9536]],[[0],[19264,18304,19264,20224,19968,20224,19264,18304,0],[19264,27840,26880,27840,28800,28544,28800,27840,26880,27840,28800,28544,28800,27840,26880,25920,7616]],26880,26880⟩,⟨32,128,-16,-16,[31,63],[],[[0,192,695,416,928,526,594,82,0],[928,846,334,402,0,512,233,736,928]],[[110,389,901,526,1038,526,654,389,0],[1038,649,384,512,0,512,137,649,928]],[[0],[0,192,695,416,928,526,594,82,0],[928,1120,1623,1541,1856,1774,1522,1440,928,1440,1623,1664,1856,1454,1522,1010,928]],[[0],[110,389,901,526,1038,526,654,389,0],[1148,1427,1939,1564,2076,1687,1692,1550,1038,1550,1829,1687,1966,1454,1582,1317,928]],928,1038⟩,⟨33,160,-16,-16,[32,65],[],[[0,640,1280,3200,3840,3200,1280,640,0],[3840,3200,1280,640,0,640,1280,3200,3840]],[[0,640,1280,3200,3840,3200,1280,640,0],[3840,3200,1280,640,0,640,1280,3200,3840]],[[0],[0,640,1280,3200,3840,3200,1280,640,0],[3840,4480,5120,7040,7680,7040,6400,4480,3840,4480,6400,7040,7680,7040,5120,4480,3840]],[[0],[0,640,1280,3200,3840,3200,1280,640,0],[3840,4480,5120,7040,7680,7040,6400,4480,3840,4480,6400,7040,7680,7040,5120,4480,3840]],3840,3840⟩,⟨34,128,-16,-16,[33,67],[],[[0,512,1024,576,896,576,1024,512,0],[1024,512,0,448,128,448,0,512,1024]],[[0,512,1024,576,896,576,1088,512,0],[1088,512,0,512,192,512,64,576,1088]],[[0],[0,512,1024,576,896,576,1024,512,0],[1024,1536,2048,1600,1920,1600,2048,1536,1024,1536,2048,1600,1920,1600,2048,1536,1024]],[[0],[0,512,1024,576,896,576,1088,512,0],[1088,1600,2112,1664,1984,1664,2176,1600,1088,1600,2112,1664,1984,1664,2176,1600,1088]],1024,1088⟩,⟨35,192,-16,-16,[34,69],[],[[0,768,640,2304,1920,2304,640,768,0],[2304,1536,768,0,384,0,768,1536,2304]],[[0,768,640,2304,1920,2304,640,768,0],[2304,1536,768,0,384,0,768,1536,2304]],[[0],[0,768,640,2304,1920,2304,640,768,0],[2304,3072,2944,4608,4224,4608,3840,3072,2304,3072,3840,4608,4224,4608,2944,3072,2304]],[[0],[0,768,640,2304,1920,2304,640,768,0],[2304,3072,2944,4608,4224,4608,3840,3072,2304,3072,3840,4608,4224,4608,2944,3072,2304]],2304,2304⟩,⟨36,96,0,0,[35],[71],[[0,384,1536,3456,6144,9600,13824,18816,24576]],[[0,384,1536,3456,6144,9600,13824,18816,24576]],[[0],[0,384,1536,3456,6144,9600,13824,18816,24576]],[[0],[0,384,1536,3456,6144,9600,13824,18816,24576]],0,0⟩,⟨37,288,-16,-16,[36,73],[],[[0,14848,16000,16384,16512,16384,16000,14848,16000],[0,5888,4736,4352,4224,4352,4736,5888,7040]],[[16000,14848,16000,16384,16512,16384,16000,14848,0],[2816,1664,512,128,0,128,512,1664,512]],[[0],[0,14848,16000,16384,16512,16384,16000,14848,16000],[0,14848,20736,21888,22272,22400,22272,21888,20736,21888,23040,23424,23552,23424,23040,21888,23040]],[[0],[16000,14848,16000,16384,16512,16384,16000,14848,0],[18816,17664,18816,19200,19328,19200,18816,17664,16512,17664,18048,18176,18048,17664,16512,15360,512]],20736,16512⟩,⟨38,144,-16,-16,[37,75],[],[[0,576,1152,576,1152,576,1152,576,0],[1152,576,0,576,0,576,0,576,1152]],[[0,576,1152,576,1152,576,1152,576,0],[1152,576,0,576,0,576,0,576,1152]],[[0],[0,576,1152,576,1152,576,1152,576,0],[1152,1728,2304,1728,2304,1728,2304,1728,1152,1728,2304,1728,2304,1728,2304,1728,1152]],[[0],[0,576,1152,576,1152,576,1152,576,0],[1152,1728,2304,1728,2304,1728,2304,1728,1152,1728,2304,1728,2304,1728,2304,1728,1152]],1152,1152⟩,⟨39,192,-16,-16,[38,77],[],[[0,768,1536,3840,6144,3840,1536,768,0],[6144,5376,3072,768,0,768,3072,5376,6144]],[[0,768,1536,3840,6144,3840,1536,768,0],[6144,5376,3072,768,0,768,3072,5376,6144]],[[0],[0,768,1536,3840,6144,3840,1536,768,0],[6144,6912,7680,9984,12288,11520,9216,6912,6144,6912,9216,11520,12288,9984,7680,6912,6144]],[[0],[0,768,1536,3840,6144,3840,1536,768,0],[6144,6912,7680,9984,12288,11520,9216,6912,6144,6912,9216,11520,12288,9984,7680,6912,6144]],6144,6144⟩,⟨40,128,-16,0,[39],[79],[[32768,25088,18432,12800,8192,4608,2048,512,0]],[[0,512,2048,4608,8192,12800,18432,25088,32768]],[[0],[32768,25088,18432,12800,8192,4608,2048,512,0]],[[0],[0,512,2048,4608,8192,12800,18432,25088,32768]],0,0⟩]
set_option maxRecDepth 200000 in
private def c36_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[(1,3),(4,2),(10,1),(28,0)],[(29,0)],[(11,1),(30,0)],[(5,2),(31,0)],[(0,4),(2,3),(12,1),(32,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,4),(7,2)],[(15,1)],[],[(0,5),(4,3),(8,2),(16,1)],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,5),(10,2),(19,1)],[(3,4)],[(0,6),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,6),(13,2)],[(0,7),(8,3),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(29,1)],[(7,3),(17,2)],[(11,3),(30,1)],[(3,6)],[(5,5),(18,2),(31,1)],[],[],[(1,7),(19,2)]]
private def c36_domMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c36_ok_s1 : checkS1 c36_pins 8 (-1) c36_rows1 c36_cols1 c36_forbMs c36_domMs c36_bands1 c36_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c36_ok_tot : (decide (sumI c36_rows1 + sumI c36_cols1 + sumElem (fun b => b.mX + b.mY) c36_bands1 < 8 * (4 * (298864 + 1)))) = true := by rfl

private theorem c36_kill (q : Bij81) (ob : ObeysPins c36_pins q.f)
    (hforb : ∀ i,i < 81 → (nthD c36_forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (298864 + 1) :=
  kill_by_S1 c36_ok_s1 (of_decide_eq_true c36_ok_tot) (by decide) q ob hforb

private def c30_pins : List (Nat × Nat) := [(59,0),(71,80),(79,8)]
private def c30_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,909060159638425131024384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def c30_rows1 : List Int := [0,640,872,1512,1072,2952,1112,2952,2472,3640,-2791,6415,-2553,3217,4761,4857,-3439,7272,-2598,8032,4353,3432,-3146,8140,2345,3754,4887,7224,-4366,10589,-3910,6713,4760,3203,5832,8559,680,4031,4705,6814,0,9399,0,5712,7906,622,0,9962,1112,7099,1753,6241,0,9568,3057,9059,2521,865,0,57472,0,1105,7716,6879,3305,9685,0,5610,1966,10050,0,55168,0,2408,8195,6600,3289,10129,0,51328,4920]
private def c30_cols1 : List Int := [0,21121,14736,11452,10447,11452,14751,21136,0,21128,12617,7644,5088,4332,5088,7644,12624,21129,14737,7644,3640,1828,1296,1828,3640,7644,14739,11452,5088,1828,648,324,648,1828,5088,11452,10447,4332,1296,324,0,324,1296,4332,10463,11452,5088,1828,648,324,648,1828,5088,11462,14750,7644,3640,1828,1296,1828,3640,7644,14752,21122,12617,7644,5088,4332,5088,7644,12633,21129,31209,21128,14741,11452,10464,11452,14758,21131,0]
set_option maxRecDepth 200000 in
private def c30_bands1 : List Band1 := [⟨11,10,-56,-56,[10,21,32,43,54,65,76],[],[[17,1904,1992,1992,1992,1992,1992,1904,0],[16,104,104,48,104,48,104,104,0],[0,48,48,48,48,39,48,48,0],[206,15,12,206,155,206,0,17,206],[17,240,240,216,240,216,240,240,0],[984,984,915,309,0,302,901,984,984],[17,176,176,136,136,128,176,176,0]],[[17,1904,1991,1991,1991,1991,1991,1903,0],[0,88,88,32,88,32,88,88,0],[3,49,42,49,49,49,49,49,0],[206,127,15,206,157,206,0,120,206],[16,239,239,215,239,215,239,239,0],[1056,1056,981,295,0,295,968,1056,1056],[16,175,175,135,135,135,175,175,0]],[[0],[17,1904,1992,1992,1992,1992,1992,1904,0],[33,1920,2008,2096,2096,2096,2096,2096,2096,2096,2096,2096,2096,2096,2008,1904,0],[33,1920,2008,2096,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2144,2096,2008,1904,0],[239,2126,2214,2302,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2350,2302,2214,2110,206],[256,2143,2366,2454,2542,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2590,2542,2454,2350,2110,206],[1240,3127,3350,3438,3526,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3574,3526,3438,3334,3094,1190],[1257,3144,3367,3526,3614,3702,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3750,3702,3614,3510,3334,3094,1190]],[[0],[17,1904,1991,1991,1991,1991,1991,1903,0],[17,1904,1992,2079,2079,2079,2079,2079,2079,2079,2079,2079,2079,2079,1991,1903,0],[20,1907,1995,2082,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2128,2079,1991,1903,0],[226,2113,2201,2288,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2334,2285,2197,2109,206],[242,2129,2352,2440,2527,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2573,2524,2436,2348,2109,206],[1298,3185,3408,3496,3583,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3629,3580,3492,3404,3165,1262],[1314,3201,3424,3583,3671,3758,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3804,3755,3667,3579,3404,3165,1262]],3750,3804⟩,⟨12,4,-32,-32,[11,23,35,47],[59,71],[[0,26,47,153,83,144,34,16,0],[1322,1072,787,634,618,0,490,474,276],[3262,3182,2135,804,0,57,611,931,733],[2903,2695,1742,535,0,287,1258,2055,2039]],[[275,32,50,153,98,153,34,16,0],[1318,1075,998,973,0,215,705,740,621],[3214,3189,2155,1180,19,0,918,908,268],[2706,2626,1615,494,0,374,1344,2123,1955]],[[0],[0,26,47,153,83,144,34,16,0],[1322,1348,1369,1475,1405,1466,1356,1338,1322,1072,787,634,618,508,490,474,276],[4584,4610,4631,4737,4667,4728,4648,4600,4584,4504,4254,3969,3880,3800,3752,3736,3656,3458,2411,1549,1439,1421,1405,1207,1009],[7487,7513,7534,7640,7570,7631,7551,7503,7487,7407,7199,6949,6783,6767,6687,6639,6623,6543,6293,6008,5919,5839,5791,5775,5695,5497,4450,3588,3478,3460,3444,3246,3048]],[[0],[275,32,50,153,98,153,34,16,0],[1593,1350,1368,1471,1416,1471,1352,1334,1318,1075,998,973,893,774,756,740,621],[4807,4782,4582,4685,4660,4685,4660,4548,4532,4507,4264,4187,4162,4082,3970,3954,3929,3810,2776,1801,1682,1664,1648,1529,889],[7513,7488,7408,7391,7366,7391,7366,7286,7238,7213,7133,6893,6868,6788,6708,6660,6635,6555,6436,6285,6205,6093,6077,6052,5933,5765,4731,3805,3787,3771,3652,3484,2844]],6623,6644⟩,⟨13,12,-48,-48,[12,25,38,51,64,77],[],[[17,1849,1907,1883,1883,1883,1907,1849,0],[74,74,74,0,74,50,74,74,58],[394,418,365,303,0,302,352,418,394],[118,118,13,118,47,118,0,118,118],[24,168,168,120,120,120,168,168,0],[1168,1168,928,285,0,278,928,1168,1168]],[[16,1847,1903,1881,1881,1879,1903,1847,0],[73,80,80,58,73,0,80,80,58],[395,422,367,303,0,310,359,422,400],[287,7,183,287,217,287,168,0,287],[23,167,167,119,119,119,167,167,0],[1258,1258,1018,280,0,280,1018,1258,1258]],[[0],[17,1849,1907,1883,1883,1883,1907,1849,0],[91,1923,1981,1981,1981,1957,1981,1981,1981,1981,1981,1957,1981,1981,1965,1907,58],[485,2317,2375,2399,2399,2399,2375,2399,2399,2399,2399,2399,2375,2399,2399,2399,2399,2399,2375,2399,2399,2383,2359,2301,452],[603,2435,2493,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2517,2501,2477,2419,570],[627,2459,2603,2661,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2685,2669,2645,2587,2419,570],[1795,3627,3771,3829,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3853,3837,3813,3755,3587,1738]],[[0],[16,1847,1903,1881,1881,1879,1903,1847,0],[89,1920,1976,1983,1983,1961,1976,1983,1983,1983,1976,1961,1983,1983,1961,1905,58],[484,2315,2371,2398,2405,2405,2383,2398,2405,2405,2405,2405,2383,2405,2405,2405,2405,2398,2383,2405,2405,2383,2361,2305,458],[771,2602,2658,2685,2692,2692,2685,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2670,2692,2692,2670,2648,2592,745],[794,2625,2769,2825,2852,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2859,2837,2815,2759,2592,745],[2052,3883,4027,4083,4110,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4117,4095,4073,4017,3850,2003]],3853,4117⟩,⟨14,6,-40,-40,[13,27,41,55,69],[],[[17,213,210,162,208,162,210,213,0],[135,132,134,0,127,13,135,132,138],[1159,1156,935,362,0,278,934,1160,1158],[832,812,831,313,0,326,832,833,835],[2032,2033,1332,382,0,535,1478,2033,2034]],[[17,213,210,162,207,165,210,213,0],[135,23,132,0,81,13,128,10,132],[1160,1157,931,286,0,286,916,1155,1154],[839,821,836,320,0,333,832,833,836],[2025,2028,1329,376,0,535,1473,2023,2025]],[[0],[17,213,210,162,208,162,210,213,0],[152,348,345,347,344,340,345,348,345,351,348,340,346,348,348,351,138],[1311,1507,1504,1506,1503,1500,1504,1507,1508,1510,1507,1505,1505,1507,1508,1510,1511,1509,1506,1506,1508,1508,1511,1509,1296],[2143,2339,2336,2338,2335,2337,2336,2339,2340,2342,2339,2341,2338,2339,2340,2342,2343,2345,2342,2340,2340,2342,2343,2345,2346,2344,2341,2341,2343,2344,2346,2344,2131],[4175,4371,4372,4370,4371,4369,4370,4371,4372,4374,4375,4373,4374,4371,4372,4374,4375,4377,4378,4375,4373,4374,4375,4377,4378,4379,4377,4374,4375,4376,4378,4379,4380,4378,4375,4376,4377,4379,4380,4378,4165]],[[0],[17,213,210,162,207,165,210,213,0],[152,348,345,345,342,300,345,348,342,345,342,294,339,341,342,345,132],[1312,1508,1505,1505,1502,1499,1505,1508,1505,1505,1502,1499,1499,1501,1503,1505,1502,1499,1496,1494,1496,1497,1500,1499,1286],[2151,2347,2344,2344,2341,2341,2344,2347,2344,2344,2341,2341,2338,2340,2342,2344,2341,2341,2338,2335,2335,2337,2339,2341,2338,2335,2332,2330,2332,2333,2336,2335,2122],[4176,4372,4375,4372,4372,4369,4369,4372,4375,4372,4372,4369,4369,4367,4370,4372,4372,4369,4369,4366,4363,4365,4367,4369,4369,4366,4363,4360,4360,4362,4364,4366,4363,4360,4357,4355,4357,4359,4361,4360,4147]],4373,4363⟩,⟨15,8,-40,-40,[14,29,44,74],[59],[[57,24,11,9,42,0,11,20,40],[435,986,732,134,0,637,285,1069,1027],[399,206,398,168,0,167,385,206,394],[335,303,334,112,0,110,320,298,330]],[[47,15,4,0,32,0,4,13,30],[440,989,732,136,0,648,290,1061,1029],[399,367,399,172,0,172,384,361,398],[335,243,335,116,0,116,320,302,334]],[[0],[57,24,11,9,42,0,11,20,40],[492,1043,1010,997,995,1028,986,1126,1093,1080,1078,1111,1069,1080,1089,1109,1067],[891,1442,1409,1441,1408,1427,1393,1525,1492,1524,1491,1510,1476,1511,1488,1520,1487,1507,1472,1505,1474,1494,1483,1503,1461],[1226,1777,1745,1776,1744,1775,1742,1860,1828,1859,1827,1858,1825,1846,1823,1855,1823,1854,1821,1841,1809,1841,1818,1850,1817,1837,1803,1835,1804,1824,1813,1833,1791]],[[0],[47,15,4,0,32,0,4,13,30],[487,1036,1004,993,989,1021,989,1108,1076,1065,1061,1093,1061,1065,1074,1091,1059],[886,1435,1403,1435,1403,1420,1388,1507,1475,1507,1475,1492,1460,1492,1473,1506,1474,1490,1459,1491,1459,1475,1472,1489,1457],[1221,1770,1738,1770,1738,1770,1738,1842,1810,1842,1810,1842,1810,1827,1809,1841,1809,1841,1809,1826,1794,1826,1808,1840,1808,1824,1793,1825,1793,1809,1806,1823,1791]],1809,1794⟩,⟨16,8,-40,-24,[15,31,47,63],[79],[[81,32,0,15,40,6,0,32,64],[151,119,119,142,0,142,110,78,134],[128,32,0,32,0,88,88,74,111],[74,42,65,65,33,65,57,0,57]],[[81,32,0,16,40,16,0,32,64],[152,120,121,145,0,145,113,103,135],[154,0,112,122,112,113,112,105,137],[49,17,40,41,9,41,32,0,32]],[[0],[81,32,0,15,40,6,0,32,64],[232,200,200,223,191,223,191,183,215,183,183,206,174,206,174,166,198],[360,328,328,351,319,351,320,311,343,311,311,334,302,334,303,294,326,294,294,317,285,317,286,277,309],[434,402,425,425,393,425,417,416,417,408,416,408,377,408,400,399,400,391,399,391,360,391,383,382,383,374,382,374,343,374,366,334,366]],[[0],[81,32,0,16,40,16,0,32,64],[233,201,202,226,192,226,194,185,216,185,185,209,177,209,177,167,199],[387,355,356,380,346,380,348,339,370,339,339,363,331,363,331,322,353,322,322,346,314,346,314,304,336],[436,404,427,429,397,429,421,420,421,412,421,412,380,412,404,403,404,395,404,395,363,395,387,386,387,378,387,378,346,378,368,336,368]],360,380⟩,⟨17,16,-32,-32,[16,33,50,67],[],[[17,2072,2256,2256,2256,2256,2256,2072,0],[17,128,128,128,128,128,112,128,0],[17,560,416,560,520,560,416,560,0],[64,64,0,64,64,64,0,55,64]],[[17,2072,2256,2256,2256,2256,2256,2072,0],[17,126,110,126,126,126,110,126,0],[17,559,559,559,519,559,559,559,0],[150,86,86,150,150,150,0,86,150]],[[0],[17,2072,2256,2256,2256,2256,2256,2072,0],[34,2089,2273,2384,2384,2384,2384,2384,2384,2384,2384,2384,2384,2384,2256,2072,0],[51,2106,2649,2833,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2944,2816,2632,2072,0],[115,2170,2713,2897,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,2880,2696,2136,64]],[[0],[17,2072,2256,2256,2256,2256,2256,2072,0],[34,2089,2273,2382,2382,2382,2382,2382,2382,2382,2382,2382,2382,2382,2256,2072,0],[51,2106,2648,2832,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2941,2815,2631,2072,0],[201,2256,2798,2982,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,3091,2965,2781,2222,150]],3008,3091⟩,⟨18,6,-16,-16,[17,35,53],[71],[[138,162,186,139,0,136,160,114,138],[72,96,50,23,27,0,24,48,2],[1174,1150,1038,294,0,293,919,1173,1197]],[[138,86,175,111,0,111,160,70,137],[474,450,386,0,362,412,71,412,347],[1175,1175,1014,311,0,311,958,1160,1174]],[[0],[138,162,186,139,0,136,160,114,138],[210,234,258,282,236,209,232,256,210,234,188,161,184,208,162,186,140],[1384,1408,1432,1456,1432,1386,1406,1430,1407,1431,1455,1479,1433,1406,1429,1453,1407,1431,1385,1358,1381,1405,1359,1383,1337]],[[0],[138,86,175,111,0,111,160,70,137],[612,588,649,625,561,585,634,610,611,587,523,572,523,572,507,549,484],[1787,1787,1824,1824,1800,1760,1809,1809,1786,1809,1823,1799,1747,1794,1808,1784,1785,1761,1732,1746,1732,1746,1709,1723,1658]],1407,1786⟩,⟨19,18,-32,-32,[18,37,56,75],[],[[17,1849,1928,1904,1927,1904,1928,1849,0],[18,1,18,1,18,0,18,1,18],[17,336,264,336,264,336,264,336,0],[17,0,16,0,2,0,2,0,17]],[[17,1848,1927,1903,1926,1903,1927,1848,0],[17,0,17,0,17,0,17,0,17],[17,335,263,335,263,335,263,335,0],[24,7,24,7,8,7,8,0,24]],[[0],[17,1849,1928,1904,1927,1904,1928,1849,0],[35,1867,1946,1929,1946,1929,1946,1929,1946,1929,1946,1928,1946,1929,1946,1867,18],[52,1884,2203,2282,2265,2282,2265,2282,2265,2282,2265,2282,2265,2282,2265,2282,2265,2282,2265,2282,2265,2282,2203,1867,18],[69,1901,2220,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2282,2299,2220,1884,35]],[[0],[17,1848,1927,1903,1926,1903,1927,1848,0],[34,1865,1944,1927,1944,1927,1944,1927,1944,1927,1944,1927,1944,1927,1944,1865,17],[51,1882,2200,2279,2262,2279,2262,2279,2262,2279,2262,2279,2262,2279,2262,2279,2262,2279,2262,2279,2262,2279,2200,1865,17],[75,1906,2224,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2286,2303,2224,1889,41]],2282,2286⟩,⟨20,8,-32,-16,[19,39],[59,79],[[2048,1568,1152,800,512,288,128,32,0],[0,927,929,586,724,1610,2964,4004,4089]],[[1867,1451,348,168,0,168,331,241,209],[4096,4006,2980,1617,723,593,916,931,0]],[[0],[2048,1568,1152,800,512,288,128,32,0],[2048,2975,2977,2634,2772,3658,5012,6052,6137,5657,5241,4889,4601,4377,4217,4121,4089]],[[0],[1867,1451,348,168,0,168,331,241,209],[5963,5873,5457,4431,4174,4264,4427,4337,4305,4215,3189,1826,1247,1262,1172,1140,209]],4089,4305⟩,⟨21,12,-24,-24,[20,41,62],[],[[329,195,147,10,51,0,147,203,311],[307,185,137,0,29,77,125,181,302],[461,413,365,159,0,158,352,408,456]],[[318,182,133,0,40,88,133,181,301],[278,158,110,48,0,48,108,156,277],[462,212,368,164,0,164,353,200,461]],[[0],[329,195,147,10,51,0,147,203,311],[636,514,466,332,358,406,454,510,631,497,449,312,353,388,449,505,613],[1097,1049,1001,879,831,867,988,1044,1092,1044,996,862,814,862,983,1039,1087,1026,978,772,809,857,965,1021,1069]],[[0],[318,182,133,0,40,88,133,181,301],[596,476,428,366,318,366,426,474,595,459,411,349,317,365,410,458,578],[1058,938,964,844,796,828,949,936,1057,937,963,827,779,827,948,935,1056,920,946,810,778,826,931,919,1039]],814,779⟩,⟨22,10,-24,-24,[21,43,65],[],[[162,173,53,13,0,13,53,173,160],[172,161,41,1,12,0,40,160,172],[293,280,160,40,0,40,160,280,291]],[[161,172,52,12,0,12,52,172,145],[172,160,40,0,11,0,40,160,171],[212,201,81,40,0,40,80,200,212]],[[0],[162,173,53,13,0,13,53,173,160],[334,345,334,214,174,185,225,345,334,345,225,185,173,213,333,345,332],[627,638,627,614,494,478,518,638,627,638,625,505,466,506,626,638,625,636,516,476,493,613,625,636,623]],[[0],[161,172,52,12,0,12,52,172,145],[333,344,332,212,172,184,224,344,332,343,223,183,172,212,332,343,316],[545,556,545,533,413,396,436,556,545,556,544,424,384,424,544,556,544,555,435,395,412,532,544,555,528]],466,384⟩,⟨23,22,-24,-24,[22,45,68],[],[[17,2016,2133,2147,2091,2147,2133,2016,0],[17,896,862,875,883,875,862,896,0],[17,504,416,483,435,483,416,504,0]],[[16,2015,2111,2125,2090,2125,2111,2015,0],[17,895,861,874,882,874,861,895,0],[17,504,410,482,434,482,416,504,0]],[[0],[17,2016,2133,2147,2091,2147,2133,2016,0],[34,2033,2912,3029,3043,3009,3043,3030,3022,3030,3043,3009,3043,3029,2912,2016,0],[51,2050,2929,3416,3533,3547,3513,3547,3534,3526,3534,3547,3513,3547,3534,3526,3534,3547,3513,3547,3533,3416,2912,2016,0]],[[0],[16,2015,2111,2125,2090,2125,2111,2015,0],[33,2032,2910,3006,3020,2986,3020,3007,2999,3007,3020,2986,3020,3006,2910,2015,0],[50,2049,2927,3414,3510,3524,3490,3524,3511,3503,3511,3524,3490,3524,3511,3503,3511,3524,3490,3524,3510,3414,2910,2015,0]],3513,3490⟩,⟨24,8,-8,-8,[23,47],[71],[[485,709,805,294,0,928,1088,1312,1536],[0,224,219,251,347,443,603,827,1051]],[[534,758,662,0,662,758,918,1078,1302],[0,160,64,32,64,160,320,544,768]],[[0],[485,709,805,294,0,928,1088,1312,1536],[485,709,933,1029,1024,1056,1152,1312,1536,1760,1856,1787,1883,1979,2139,2363,2587]],[[0],[534,758,662,0,662,758,918,1078,1302],[534,758,918,822,790,822,918,1078,1302,1526,1430,1334,1430,1526,1686,1846,2070]],1024,790⟩,⟨25,20,-24,-24,[24,49,74],[],[[17,392,312,385,312,376,312,392,0],[182,109,141,102,0,102,128,109,182],[160,74,160,80,0,80,160,80,160]],[[16,391,311,375,311,375,311,391,0],[183,119,144,103,0,103,129,112,183],[160,96,160,80,0,80,160,96,160]],[[0],[17,392,312,385,312,376,312,392,0],[199,574,501,567,494,558,494,574,501,574,494,567,494,558,501,574,182],[359,734,661,734,661,727,654,734,661,734,661,734,654,734,661,734,661,734,654,727,661,734,661,734,342]],[[0],[16,391,311,375,311,375,311,391,0],[199,574,510,558,494,558,494,574,510,574,494,558,494,558,503,574,183],[359,734,670,734,670,718,654,734,670,734,670,734,654,734,670,734,670,734,654,718,663,734,670,734,343]],654,654⟩,⟨26,12,-24,-24,[25,51,77],[],[[252,251,107,59,59,0,107,251,251],[193,192,48,2,1,0,48,192,193],[336,336,192,48,0,48,101,336,335]],[[251,250,106,0,57,58,106,250,249],[194,193,49,1,0,1,49,193,192],[241,242,22,48,0,48,7,240,241]],[[0],[252,251,107,59,59,0,107,251,251],[445,444,443,299,253,252,300,444,445,444,300,253,252,299,443,444,444],[781,781,780,779,635,589,636,781,781,781,780,636,589,636,780,781,780,780,636,588,635,779,780,780,779]],[[0],[251,250,106,0,57,58,106,250,249],[445,444,443,299,251,252,300,444,443,442,298,250,251,299,443,442,441],[686,687,686,685,541,493,541,685,686,685,684,540,492,540,684,685,684,683,539,491,539,683,684,683,682]],589,492⟩,⟨27,18,-24,-24,[26,53,80],[],[[157,106,34,0,34,0,34,106,139],[123,157,0,34,0,34,106,140,106],[169,0,46,13,46,13,46,0,152]],[[185,72,0,46,62,46,0,72,185],[123,139,26,16,0,16,67,139,123],[139,26,72,0,16,0,72,26,139]],[[0],[157,106,34,0,34,0,34,106,139],[280,314,263,191,157,191,263,297,263,296,140,174,140,212,246,279,245],[449,483,432,360,327,360,432,466,432,466,415,343,310,381,415,449,415,448,292,326,292,364,398,431,397]],[[0],[185,72,0,46,62,46,0,72,185],[308,324,211,201,185,201,252,324,308,324,211,201,185,201,252,324,308],[447,463,380,396,324,340,391,463,447,463,380,396,324,396,391,463,447,463,380,340,324,396,391,463,447]],310,324⟩,⟨28,12,-16,-16,[27,55],[],[[97,145,198,246,0,232,184,136,88],[158,110,62,14,48,0,48,96,149]],[[52,100,158,206,0,193,145,97,54],[152,109,61,13,48,0,48,96,154]],[[0],[97,145,198,246,0,232,184,136,88],[255,303,356,404,356,390,342,294,246,294,347,395,328,381,333,285,237]],[[0],[52,100,158,206,0,193,145,97,54],[204,252,310,358,315,345,302,254,206,254,312,360,289,347,299,251,208]],246,206⟩,⟨29,28,-16,-16,[28,57],[],[[0,2463,2575,2687,2671,2687,2575,2463,2575],[0,1159,1047,935,951,935,1047,1159,1271]],[[2591,2479,2591,2703,2687,2703,2591,2479,0],[336,224,112,0,16,0,112,224,112]],[[0],[0,2463,2575,2687,2671,2687,2575,2463,2575],[0,2463,3622,3734,3846,3830,3846,3734,3622,3734,3846,3958,3942,3958,3846,3734,3846]],[[0],[2591,2479,2591,2703,2687,2703,2591,2479,0],[2927,2815,2927,3039,3023,3039,2927,2815,2703,2815,2927,2911,2927,2815,2703,2591,112]],3622,2703⟩,⟨30,8,-16,-16,[29],[59],[[2048,1568,1152,800,512,288,128,32,0]],[[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],0,0⟩,⟨31,30,-16,-16,[30,61],[],[[0,2263,2383,2503,2471,2503,2383,2263,2383],[0,1047,927,807,839,807,927,1047,1167]],[[2399,2279,2399,2519,2487,2519,2399,2279,0],[360,240,120,0,32,0,120,240,120]],[[0],[0,2263,2383,2503,2471,2503,2383,2263,2383],[0,2263,3310,3430,3550,3518,3550,3430,3310,3430,3550,3670,3638,3670,3550,3430,3550]],[[0],[2399,2279,2399,2519,2487,2519,2399,2279,0],[2759,2639,2759,2879,2847,2879,2759,2639,2519,2639,2759,2727,2759,2639,2519,2399,120]],3310,2519⟩,⟨32,16,-16,-16,[31,63],[],[[105,41,15,2,56,0,10,73,121],[0,48,111,121,65,119,106,80,16]],[[105,56,15,0,57,0,8,56,120],[0,64,112,120,63,120,105,64,15]],[[0],[105,41,15,2,56,0,10,73,121],[105,153,216,226,170,224,211,185,121,184,232,242,192,240,227,201,137]],[[0],[105,56,15,0,57,0,8,56,120],[105,169,217,225,176,225,210,177,120,184,232,240,183,240,225,184,135]],121,120⟩,⟨33,20,-16,-16,[32,65],[],[[0,80,160,400,416,400,160,80,0],[416,336,96,16,0,16,96,336,416]],[[6,86,166,400,425,400,160,80,0],[425,345,105,25,0,25,105,339,419]],[[0],[0,80,160,400,416,400,160,80,0],[416,496,576,816,832,816,736,496,416,496,736,816,832,816,576,496,416]],[[0],[6,86,166,400,425,400,160,80,0],[431,511,591,825,850,825,745,505,425,505,739,819,844,819,579,499,419]],416,425⟩,⟨34,16,-16,-16,[33,67],[],[[0,64,128,73,95,73,137,64,0],[137,64,0,64,42,64,9,73,137]],[[0,64,136,72,95,72,136,64,0],[136,64,0,64,41,64,0,57,136]],[[0],[0,64,128,73,95,73,137,64,0],[137,201,265,210,232,210,274,201,137,201,265,210,232,210,274,201,137]],[[0],[0,64,136,72,95,72,136,64,0],[136,200,272,208,231,208,272,200,136,200,272,208,231,208,272,200,136]],137,136⟩,⟨35,24,-16,-16,[34,69],[],[[0,96,192,480,384,321,136,96,0],[480,384,255,159,96,0,96,384,480]],[[7,103,199,487,391,328,138,96,0],[487,391,255,159,96,0,96,384,480]],[[0],[0,96,192,480,384,321,136,96,0],[480,576,672,960,864,801,705,576,480,576,864,960,864,801,616,576,480]],[[0],[7,103,199,487,391,328,138,96,0],[494,590,686,974,878,815,719,583,487,583,871,967,871,808,618,576,480]],480,487⟩,⟨36,12,0,0,[35],[71],[[0,48,192,432,768,1200,1728,2352,3072]],[[0,48,192,432,768,1200,1728,2352,3072]],[[0],[0,48,192,432,768,1200,1728,2352,3072]],[[0],[0,48,192,432,768,1200,1728,2352,3072]],0,0⟩,⟨37,36,-16,-16,[36,73],[],[[288,144,288,336,352,264,288,144,0],[352,208,64,88,0,16,64,208,64]],[[288,144,288,336,352,336,288,144,0],[352,208,64,16,0,16,64,208,64]],[[0],[288,144,288,336,352,264,288,144,0],[640,496,640,688,704,616,640,496,352,496,544,560,472,496,352,208,64]],[[0],[288,144,288,336,352,336,288,144,0],[640,496,640,688,704,688,640,496,352,496,544,560,544,496,352,208,64]],352,352⟩,⟨38,18,-16,-16,[37,75],[],[[0,72,144,72,144,72,144,72,0],[144,72,0,72,0,72,0,72,144]],[[0,72,144,72,144,72,144,72,0],[144,72,0,72,0,72,0,72,144]],[[0],[0,72,144,72,144,72,144,72,0],[144,216,288,216,288,216,288,216,144,216,288,216,288,216,288,216,144]],[[0],[0,72,144,72,144,72,144,72,0],[144,216,288,216,288,216,288,216,144,216,288,216,288,216,288,216,144]],144,144⟩,⟨39,24,-16,-16,[38,77],[],[[0,96,192,480,768,480,192,96,0],[768,672,307,96,0,96,384,672,768]],[[7,103,199,487,775,480,192,96,0],[775,679,384,96,0,96,384,672,768]],[[0],[0,96,192,480,768,480,192,96,0],[768,864,960,1248,1536,1440,1152,864,768,864,1152,1440,1536,1248,960,864,768]],[[0],[7,103,199,487,775,480,192,96,0],[782,878,974,1262,1550,1454,1159,871,775,871,1159,1447,1543,1248,960,864,768]],768,775⟩,⟨40,16,-16,0,[39],[79],[[4096,3136,2304,1600,1024,576,256,64,0]],[[0,64,256,576,1024,1600,2304,3136,4096]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[0,64,256,576,1024,1600,2304,3136,4096]],0,0⟩]
set_option maxRecDepth 200000 in
private def c30_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(0,1),(11,0)],[(12,0)],[(1,1),(13,0)],[(14,0)],[(2,1),(15,0)],[(16,0)],[(3,1),(17,0)],[(18,0)],[(4,1),(19,0)],[(20,0)],[(5,1),(21,0)],[(0,2),(22,0)],[(6,1),(23,0)],[(24,0)],[(1,2),(7,1),(25,0)],[(26,0)],[(8,1),(27,0)],[(2,2),(28,0)],[(9,1),(29,0)],[],[(3,2),(10,1)],[],[(0,3),(11,1)],[(4,2)],[(12,1)],[],[(1,3),(5,2),(13,1)],[],[(14,1)],[(6,2)],[(2,3),(15,1)],[],[(7,2),(16,1)],[(0,4)],[(3,3),(17,1)],[(8,2)],[(18,1)],[],[],[],[(20,1)],[(10,2)],[(5,3),(21,1)],[(2,4)],[(0,5),(11,2),(22,1)],[],[(6,3),(23,1)],[(12,2)],[(3,4),(24,1)],[],[],[],[(26,1)],[(4,3),(14,2)],[(8,3),(27,1)],[(0,6)],[(2,5),(15,2),(28,1)],[],[],[(16,2)]]
private def c30_domMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c30_ok_s1 : checkS1 c30_pins 1 (-1) c30_rows1 c30_cols1 c30_forbMs c30_domMs c30_bands1 c30_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c30_ok_tot : (decide (sumI c30_rows1 + sumI c30_cols1 + sumElem (fun b => b.mX + b.mY) c30_bands1 < 1 * (4 * (298864 + 1)))) = true := by rfl

private theorem c30_kill (q : Bij81) (ob : ObeysPins c30_pins q.f)
    (hforb : ∀ i,i < 81 → (nthD c30_forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (298864 + 1) :=
  kill_by_S1 c30_ok_s1 (of_decide_eq_true c30_ok_tot) (by decide) q ob hforb

private def c40a_pins : List (Nat × Nat) := [(59,0),(71,80),(79,8)]
private def c40a_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33065788752124371271680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def c40a_rows1 : List Int := [0,640,872,1512,1072,2952,1112,2952,2472,3640,-2839,6286,-2599,3207,4728,4855,-3487,7312,-2631,7994,4413,3389,-3215,8685,2297,3755,4890,7330,-4407,9128,-1760,6757,4718,3193,5808,7760,-2751,4006,4709,8906,0,9519,0,5622,7921,574,0,9845,1112,7091,1705,6206,0,9487,3161,9072,2473,856,0,57472,0,1096,7761,6814,3297,9718,0,5592,1918,10149,0,55168,0,1896,8209,6541,3248,10150,0,51328,4853]
private def c40a_cols1 : List Int := [0,21155,14770,11468,10456,11468,14807,21183,0,21179,12624,7644,5088,4332,5088,7644,12624,21179,14789,7644,3640,1828,1296,1828,3640,7644,14778,11468,5088,1828,648,324,648,1828,5088,11489,10461,4332,1296,324,0,324,1296,4332,10495,11468,5088,1828,648,324,648,1828,5088,11492,15128,7644,3640,1828,1296,1828,3640,7644,14806,21179,12624,7644,5088,4332,5088,7644,12624,21179,31186,21159,14782,11468,10480,11468,14998,21183,0]
set_option maxRecDepth 200000 in
private def c40a_bands1 : List Band1 := [⟨11,10,-56,-56,[10,21,32,43,54,65,76],[],[[24,1920,2008,2008,2008,2008,2008,1920,0],[20,137,137,84,100,84,137,137,0],[53,117,117,53,0,53,117,117,53],[222,117,24,222,190,222,0,120,222],[24,232,232,208,104,208,232,232,0],[878,878,838,237,0,237,792,878,878],[24,192,192,152,152,144,192,192,0]],[[34,1935,2023,2023,2023,2023,2023,1935,0],[10,98,98,42,98,42,98,98,0],[21,21,21,21,21,21,21,21,0],[248,89,38,248,228,248,0,89,248],[34,144,144,120,120,120,144,144,0],[945,945,871,284,0,284,857,945,945],[27,200,200,160,160,160,200,200,0]],[[0],[24,1920,2008,2008,2008,2008,2008,1920,0],[44,1940,2057,2145,2145,2145,2145,2145,2145,2145,2145,2145,2145,2145,2057,1920,0],[97,1993,2110,2198,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2198,2110,1973,53],[319,2215,2332,2420,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2420,2332,2195,275],[343,2239,2447,2564,2652,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2652,2564,2427,2195,275],[1221,3117,3325,3442,3530,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3594,3530,3442,3305,3073,1153],[1245,3141,3349,3517,3634,3722,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3786,3722,3634,3497,3305,3073,1153]],[[0],[34,1935,2023,2023,2023,2023,2023,1935,0],[44,1945,2033,2121,2121,2121,2121,2121,2121,2121,2121,2121,2121,2121,2033,1935,0],[65,1966,2054,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2142,2121,2033,1935,0],[313,2214,2302,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2369,2281,2183,248],[347,2248,2358,2446,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2534,2513,2425,2327,2183,248],[1292,3193,3303,3391,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3479,3458,3370,3272,3128,1193],[1319,3220,3393,3503,3591,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3679,3658,3570,3472,3328,3128,1193]],3786,3679⟩,⟨12,4,-32,-32,[11,23,35,47],[59,71],[[107,67,27,137,70,134,0,46,14],[1259,945,596,0,571,437,354,451,317],[3212,3172,2112,815,0,928,896,942,782],[2859,2651,1705,533,0,237,1156,2051,2019]],[[426,136,120,254,182,254,0,126,110],[1339,1049,950,336,0,208,666,710,630],[3230,3214,2139,816,0,43,936,920,840],[2813,2733,1614,478,0,336,1296,2185,2099]],[[0],[107,67,27,137,70,134,0,46,14],[1366,1326,1286,1396,1329,1393,1259,1305,1273,959,610,617,585,451,497,465,331],[4578,4538,4498,4608,4568,4605,4565,4517,4485,4445,4131,3829,3797,3757,3709,3677,3637,3503,2443,1527,1393,1439,1407,1273,1113],[7437,7397,7357,7467,7427,7464,7424,7376,7344,7304,7096,6782,6656,6624,6584,6536,6504,6464,6154,5848,5816,5776,5728,5696,5656,5522,4462,3546,3490,3458,3426,3292,3132]],[[0],[426,136,120,254,182,254,0,126,110],[1765,1475,1459,1593,1521,1593,1339,1465,1449,1159,1060,920,964,884,836,820,740],[4995,4979,4689,4823,4807,4823,4807,4695,4679,4663,4373,4274,4194,4178,4098,4050,4034,3954,2879,1884,1804,1756,1740,1660,1580],[7808,7792,7712,7636,7620,7636,7620,7540,7492,7476,7396,7106,7008,6992,6911,6864,6848,6767,6687,6379,6363,6283,6235,6219,6139,6053,4978,3989,3941,3925,3845,3765,3679]],6520,6848⟩,⟨13,12,-48,-48,[12,25,38,51,64,77],[],[[24,1864,1920,1896,1896,1896,1920,1864,0],[89,89,89,0,89,65,89,89,68],[387,411,328,301,0,301,301,411,375],[134,134,28,134,73,134,0,134,134],[24,144,144,96,96,96,144,144,0],[1126,1126,886,277,0,277,886,1126,1126]],[[35,1880,1936,1912,1912,1912,1936,1880,0],[79,100,100,0,84,0,100,100,69],[382,424,342,308,0,308,305,424,393],[260,0,138,260,208,260,100,0,260],[34,199,199,151,111,151,199,199,0],[1241,1241,1001,276,0,300,905,1241,1241]],[[0],[24,1864,1920,1896,1896,1896,1920,1864,0],[113,1953,2009,2009,2009,1985,2009,2009,2009,2009,2009,1985,2009,2009,1988,1932,68],[500,2340,2396,2420,2420,2420,2396,2420,2420,2420,2420,2420,2396,2420,2420,2420,2420,2420,2396,2420,2420,2399,2363,2307,443],[634,2474,2530,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2554,2533,2497,2441,577],[658,2498,2618,2674,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2698,2677,2641,2585,2441,577],[1784,3624,3744,3800,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3824,3803,3767,3711,3567,1703]],[[0],[35,1880,1936,1912,1912,1912,1936,1880,0],[114,1959,2015,2036,2036,2012,2020,2036,2036,2036,2020,2012,2036,2036,2005,1949,69],[496,2341,2397,2439,2460,2460,2436,2444,2460,2460,2460,2460,2436,2460,2460,2460,2460,2444,2436,2460,2460,2429,2398,2342,462],[756,2601,2657,2699,2720,2720,2699,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2696,2720,2720,2689,2658,2602,722],[790,2635,2800,2856,2898,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2888,2857,2801,2602,722],[2031,3876,4041,4097,4139,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4129,4098,4042,3843,1963]],3824,4160⟩,⟨14,6,-40,-40,[13,27,41,55,69],[],[[24,210,201,153,186,153,201,210,0],[115,82,100,0,58,29,101,71,113],[1128,1131,929,277,0,277,913,1128,1137],[795,761,780,296,0,325,781,790,793],[1995,1990,1291,365,0,533,1432,1990,1995]],[[34,232,223,175,201,175,223,232,0],[128,102,106,0,72,32,101,90,101],[1128,1136,910,275,0,275,869,1109,1118],[812,785,790,299,0,332,785,793,785],[2086,2105,1391,456,0,456,1353,2077,2086]],[[0],[24,210,201,153,186,153,201,210,0],[139,325,316,310,301,268,316,325,302,323,314,268,302,311,314,323,113],[1267,1453,1456,1447,1441,1432,1444,1453,1456,1462,1454,1447,1438,1444,1453,1462,1454,1460,1451,1430,1439,1448,1451,1460,1250],[2062,2248,2251,2242,2236,2227,2239,2248,2251,2257,2249,2242,2234,2239,2248,2257,2252,2255,2247,2240,2234,2243,2252,2255,2250,2253,2244,2229,2238,2241,2250,2253,2043],[4057,4243,4246,4241,4232,4226,4234,4243,4246,4252,4247,4239,4232,4234,4243,4252,4247,4252,4245,4237,4230,4238,4247,4252,4247,4250,4243,4235,4233,4242,4247,4250,4245,4248,4239,4228,4233,4240,4245,4248,4038]],[[0],[34,232,223,175,201,175,223,232,0],[162,360,351,338,329,304,351,360,334,338,324,304,324,333,324,333,101],[1290,1488,1496,1487,1474,1465,1479,1488,1496,1478,1474,1460,1452,1461,1469,1478,1469,1456,1442,1433,1442,1451,1442,1451,1219],[2102,2300,2308,2299,2286,2277,2291,2300,2308,2290,2286,2272,2264,2273,2281,2290,2281,2268,2259,2246,2254,2263,2271,2263,2254,2241,2227,2236,2244,2236,2244,2236,2004],[4188,4386,4405,4413,4404,4391,4382,4396,4405,4413,4395,4391,4377,4369,4378,4386,4395,4386,4373,4364,4351,4359,4368,4376,4368,4359,4346,4332,4341,4349,4357,4349,4341,4327,4313,4322,4330,4322,4330,4322,4090]],4230,4351⟩,⟨15,8,-40,-40,[14,29,44,74],[59],[[80,48,16,0,38,6,8,36,56],[1000,968,725,131,0,639,1722,2504,2472],[376,210,361,165,0,165,333,210,364],[312,268,297,110,0,110,270,268,300]],[[69,60,20,0,32,3,20,48,35],[443,973,706,136,0,648,1514,2485,2457],[371,342,374,172,0,172,336,342,381],[323,294,326,116,0,132,288,252,333]],[[0],[80,48,16,0,38,6,8,36,56],[1080,1048,1016,1000,1038,1006,1802,2584,2552,2520,2504,2542,2510,2512,2540,2560,2528],[1456,1424,1441,1409,1414,1382,2178,2960,2928,2945,2913,2918,2886,2917,2916,2948,2916,2921,2889,2906,2874,2893,2904,2924,2892],[1768,1736,1753,1721,1738,1706,2490,3272,3240,3257,3225,3242,3210,3230,3228,3260,3228,3245,3213,3218,3186,3218,3216,3248,3216,3221,3189,3206,3174,3194,3204,3224,3192]],[[0],[69,60,20,0,32,3,20,48,35],[512,1042,1033,993,973,1005,1583,2554,2545,2517,2485,2517,2489,2505,2533,2520,2492],[883,1413,1404,1416,1407,1376,1954,2925,2916,2928,2919,2891,2860,2891,2904,2935,2926,2898,2866,2898,2870,2886,2914,2901,2873],[1206,1736,1727,1739,1730,1742,2277,3248,3239,3251,3242,3254,3245,3217,3227,3258,3249,3261,3252,3224,3193,3224,3237,3268,3259,3231,3199,3231,3203,3219,3247,3234,3206]],3186,3193⟩,⟨16,8,-40,-24,[15,31,47,63],[79],[[87,31,33,4,33,0,33,31,63],[99,67,24,77,45,77,0,43,75],[157,61,29,61,29,101,103,0,133],[161,129,161,139,0,139,137,105,137]],[[75,0,2,2,26,2,2,0,41],[145,113,72,128,0,128,96,79,111],[294,0,221,262,245,277,245,137,260],[74,42,0,57,25,57,24,8,40]],[[0],[87,31,33,4,33,0,33,31,63],[186,154,132,164,132,164,132,130,162,130,108,140,108,140,108,106,138],[343,311,289,321,289,321,289,287,319,287,265,297,265,297,265,263,295,263,241,273,241,273,241,239,271],[504,472,504,482,450,482,480,482,480,458,480,458,426,458,456,458,456,434,456,434,402,434,432,434,432,410,432,410,378,410,408,376,408]],[[0],[75,0,2,2,26,2,2,0,41],[220,188,147,203,171,203,171,154,186,154,130,169,137,169,137,120,152],[514,482,441,497,465,497,465,448,480,448,480,463,431,463,431,414,446,414,446,429,397,429,397,380,412],[588,556,524,571,539,571,554,522,554,522,554,537,505,537,520,537,520,488,520,503,471,503,486,503,486,454,486,469,437,469,437,420,452]],402,505⟩,⟨17,16,-32,-32,[16,33,50,67],[],[[24,2088,2272,2272,2272,2272,2272,2088,0],[24,115,99,115,115,115,99,115,0],[24,576,453,576,536,576,453,576,0],[160,96,96,160,160,160,0,96,160]],[[35,2104,2288,2288,2288,2288,2288,2104,0],[34,156,140,156,156,156,140,156,0],[34,591,571,591,551,591,571,591,0],[64,64,0,64,43,64,0,64,43]],[[0],[24,2088,2272,2272,2272,2272,2272,2088,0],[48,2112,2296,2387,2387,2387,2387,2387,2387,2387,2387,2387,2387,2387,2272,2088,0],[72,2136,2688,2872,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2963,2848,2664,2088,0],[232,2296,2848,3032,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3123,3008,2824,2248,160]],[[0],[35,2104,2288,2288,2288,2288,2288,2104,0],[69,2138,2322,2444,2444,2444,2444,2444,2444,2444,2444,2444,2444,2444,2288,2104,0],[103,2172,2729,2913,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,3035,2879,2695,2104,0],[167,2236,2793,2977,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3099,3078,2922,2738,2147,43]],3123,3099⟩,⟨18,6,-16,-16,[17,35,53],[71],[[89,59,137,118,0,110,86,59,77],[917,941,908,882,900,0,248,867,576],[1132,1108,915,301,0,304,1081,1105,1129]],[[83,107,150,131,0,131,113,94,118],[371,395,371,352,376,357,0,357,338],[1132,1113,913,251,0,283,875,1123,1166]],[[0],[89,59,137,118,0,110,86,59,77],[1006,1030,1054,1078,1059,1027,1051,1027,1000,1018,986,959,977,953,926,944,653],[2138,2162,2186,2210,2191,2167,2183,2159,2135,2159,2183,2207,2188,2156,2180,2156,2129,2147,2115,2088,2106,2082,2055,2073,1782]],[[0],[83,107,150,131,0,131,113,94,118],[454,478,521,545,526,502,526,508,489,513,489,470,494,475,451,475,456],[1586,1610,1653,1677,1658,1639,1658,1640,1621,1645,1687,1711,1692,1668,1692,1674,1655,1679,1655,1636,1660,1641,1617,1641,1622]],2135,1621⟩,⟨19,18,-32,-32,[18,37,56,75],[],[[24,1864,1944,1920,1928,1920,1944,1864,0],[42,34,42,3,42,0,42,34,26],[24,352,280,352,280,352,280,352,0],[29,21,29,21,0,21,1,21,29]],[[34,1880,1944,1920,1944,1920,1944,1880,0],[8,0,8,0,8,0,8,0,2],[34,367,295,367,295,367,295,367,0],[47,39,37,39,47,39,0,39,47]],[[0],[24,1864,1944,1920,1928,1920,1944,1864,0],[66,1906,1986,1978,1986,1962,1986,1978,1986,1978,1986,1962,1986,1978,1970,1890,26],[90,1930,2258,2338,2330,2338,2330,2338,2330,2338,2330,2338,2330,2338,2330,2338,2330,2338,2330,2338,2330,2322,2242,1890,26],[119,1959,2287,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2367,2359,2351,2271,1919,55]],[[0],[34,1880,1944,1920,1944,1920,1944,1880,0],[42,1888,1952,1944,1952,1944,1952,1944,1952,1944,1952,1944,1952,1944,1946,1882,2],[76,1922,2255,2319,2311,2319,2311,2319,2311,2319,2311,2319,2311,2319,2311,2319,2311,2319,2311,2319,2311,2313,2249,1882,2],[123,1969,2302,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2366,2358,2360,2296,1929,49]],2359,2358⟩,⟨20,8,-32,-16,[19,39],[59,79],[[2240,1760,1344,169,7,166,320,160,0],[806,304,307,0,139,1024,2016,1856,1696]],[[34,30,344,190,22,224,128,32,0],[2575,2479,47,1903,999,879,977,1180,0]],[[0],[2240,1760,1344,169,7,166,320,160,0],[3046,2566,2547,2240,2379,3264,4256,4096,3936,3456,3040,2182,2336,2176,2016,1856,1696]],[[0],[34,30,344,190,22,224,128,32,0],[2609,2605,2919,2823,2669,2799,2703,2607,2575,2479,1935,1903,1404,1308,1212,1180,0]],1888,2575⟩,⟨21,12,-24,-24,[20,41,62],[],[[259,175,119,4,49,0,119,175,235],[210,139,83,48,0,48,71,142,198],[407,347,329,157,0,157,301,347,395]],[[245,148,100,0,40,0,92,151,211],[205,152,104,48,0,48,108,156,215],[402,220,342,164,0,164,305,220,412]],[[0],[259,175,119,4,49,0,119,175,235],[469,398,342,307,259,307,330,401,457,374,318,283,247,283,317,377,433],[876,816,798,727,671,714,770,816,864,804,786,703,654,702,758,804,852,780,762,678,642,678,734,780,828]],[[0],[245,148,100,0,40,0,92,151,211],[450,397,349,293,245,293,353,401,460,363,315,259,255,259,319,367,426],[852,799,792,739,691,695,755,803,862,809,802,705,658,706,765,813,872,775,768,671,667,672,731,779,838]],655,658⟩,⟨22,10,-24,-24,[21,43,65],[],[[181,172,52,9,0,9,52,172,177],[177,168,48,8,0,5,45,165,177],[292,280,160,40,0,40,160,280,288]],[[184,172,52,12,0,12,52,172,160],[184,172,52,12,0,12,52,172,160],[268,280,160,40,0,40,136,256,268]],[[0],[181,172,52,9,0,9,52,172,177],[358,349,340,220,181,186,229,349,358,349,229,186,177,217,337,349,354],[650,641,632,620,500,478,521,641,650,641,629,509,469,509,629,641,646,637,517,474,497,617,629,637,642]],[[0],[184,172,52,12,0,12,52,172,160],[368,356,344,224,184,196,236,356,344,332,212,172,184,224,344,332,320],[636,648,636,624,504,464,504,624,636,624,612,492,452,492,612,624,612,600,480,440,480,600,612,600,588]],469,452⟩,⟨23,22,-24,-24,[22,45,68],[],[[24,2032,2149,2163,2128,2163,2149,2032,0],[24,912,877,891,899,891,877,912,0],[24,520,427,499,451,499,432,520,0]],[[34,2047,2164,2178,2143,2178,2164,2047,0],[34,927,893,906,914,906,893,927,0],[34,536,448,514,466,514,448,536,0]],[[0],[24,2032,2149,2163,2128,2163,2149,2032,0],[48,2056,2944,3061,3075,3040,3075,3062,3054,3062,3075,3040,3075,3061,2944,2032,0],[72,2080,2968,3464,3581,3595,3560,3595,3582,3574,3582,3595,3561,3595,3582,3574,3582,3595,3560,3595,3581,3464,2944,2032,0]],[[0],[34,2047,2164,2178,2143,2178,2164,2047,0],[68,2081,2974,3091,3105,3071,3105,3092,3084,3092,3105,3071,3105,3091,2974,2047,0],[102,2115,3008,3510,3627,3641,3607,3641,3628,3620,3628,3641,3607,3641,3628,3620,3628,3641,3607,3641,3627,3510,2974,2047,0]],3561,3607⟩,⟨24,8,-8,-8,[23,47],[71],[[528,752,912,880,0,443,1086,1246,1470],[0,78,46,78,174,334,494,718,942]],[[0,224,128,96,128,224,375,535,759],[0,151,55,23,55,151,311,535,759]],[[0],[528,752,912,880,0,443,1086,1246,1470],[528,752,912,990,958,990,1086,1246,1470,1694,1854,1822,1644,1804,2028,2188,2412]],[[0],[0,224,128,96,128,224,375,535,759],[0,224,375,279,247,279,375,535,759,983,887,855,887,983,1134,1294,1518]],958,247⟩,⟨25,20,-24,-24,[24,49,74],[],[[24,408,328,392,328,392,328,408,0],[181,117,131,101,0,101,103,117,181],[160,96,160,80,0,80,160,96,160]],[[34,423,359,407,343,407,343,423,0],[176,112,118,96,0,96,81,112,160],[144,96,144,80,0,64,144,80,144]],[[0],[24,408,328,392,328,392,328,408,0],[205,589,525,573,509,573,509,589,525,589,509,573,509,573,525,589,181],[365,749,685,749,685,733,669,749,685,749,685,749,669,749,685,749,685,749,669,733,685,749,685,749,341]],[[0],[34,423,359,407,343,407,343,423,0],[210,599,535,583,519,583,519,599,535,583,519,567,519,567,535,583,160],[354,743,695,743,679,727,679,743,695,743,679,727,663,743,679,743,679,727,663,711,679,727,679,727,304]],669,663⟩,⟨26,12,-24,-24,[25,51,77],[],[[273,261,117,69,57,0,117,261,269],[213,201,57,12,0,9,57,201,213],[348,336,192,48,0,48,98,336,345]],[[216,204,60,12,0,12,60,204,192],[216,204,60,12,0,12,60,204,192],[228,240,96,48,0,24,72,216,228]],[[0],[273,261,117,69,57,0,117,261,269],[486,474,462,318,273,282,330,474,486,474,330,282,270,318,462,474,482],[834,822,810,798,654,630,678,822,834,822,810,666,618,666,810,822,831,819,675,627,654,798,810,819,827]],[[0],[216,204,60,12,0,12,60,204,192],[432,420,408,264,216,228,276,420,408,396,252,204,216,264,408,396,384],[660,672,660,648,504,456,504,648,660,648,636,492,444,492,636,648,636,624,480,432,480,624,636,624,612]],618,444⟩,⟨27,18,-24,-24,[26,53,80],[],[[166,100,0,4,25,0,22,100,166],[238,259,194,122,97,119,0,263,238],[165,140,68,3,24,0,72,144,165]],[[176,102,72,0,40,0,2,102,142],[135,175,101,72,0,40,101,141,101],[215,72,0,39,79,39,0,72,180]],[[0],[166,100,0,4,25,0,22,100,166],[404,425,360,294,263,285,260,429,404,425,360,288,263,285,363,429,404],[569,590,565,500,434,450,476,594,569,590,565,500,429,501,573,594,569,590,525,453,435,507,573,594,569]],[[0],[176,102,72,0,40,0,2,102,142],[311,351,277,248,176,216,277,317,277,317,243,214,142,203,243,283,243],[526,566,492,463,391,431,492,532,492,532,458,429,357,418,458,498,458,497,423,394,322,383,423,463,423]],429,357⟩,⟨28,12,-16,-16,[27,55],[],[[12,60,127,175,0,146,98,50,2],[173,125,77,29,48,0,48,96,163]],[[7,55,148,196,0,163,115,67,45],[151,129,81,33,48,0,48,96,189]],[[0],[12,60,127,175,0,146,98,50,2],[185,233,300,348,300,319,271,223,175,223,290,338,242,309,261,213,165]],[[0],[7,55,148,196,0,163,115,67,45],[158,206,299,347,325,314,292,244,196,244,337,385,259,352,304,256,234]],175,196⟩,⟨29,28,-16,-16,[28,57],[],[[0,2472,2584,2696,2680,2696,2584,2472,2584],[0,1168,1056,944,960,944,1056,1168,1280]],[[2623,2511,2623,2735,2719,2735,2623,2511,0],[336,224,112,0,16,0,112,224,112]],[[0],[0,2472,2584,2696,2680,2696,2584,2472,2584],[0,2472,3640,3752,3864,3848,3864,3752,3640,3752,3864,3976,3960,3976,3864,3752,3864]],[[0],[2623,2511,2623,2735,2719,2735,2623,2511,0],[2959,2847,2959,3071,3055,3071,2959,2847,2735,2847,2959,2943,2959,2847,2735,2623,112]],3640,2735⟩,⟨30,8,-16,-16,[29],[59],[[2048,1568,1152,800,512,288,128,32,0]],[[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],0,0⟩,⟨31,30,-16,-16,[30,61],[],[[0,2272,2392,2512,2480,2512,2392,2272,2392],[0,1056,936,816,848,816,936,1056,1176]],[[240,24,240,360,328,360,240,120,0],[360,240,120,0,32,0,120,240,120]],[[0],[0,2272,2392,2512,2480,2512,2392,2272,2392],[0,2272,3328,3448,3568,3536,3568,3448,3328,3448,3568,3688,3656,3688,3568,3448,3568]],[[0],[240,24,240,360,328,360,240,120,0],[600,480,600,720,688,720,600,480,360,480,600,568,600,480,360,240,120]],3328,360⟩,⟨32,16,-16,-16,[31,63],[],[[78,95,92,53,0,53,89,119,102],[17,0,30,66,119,66,27,24,41]],[[64,0,64,34,82,34,3,35,78],[4,47,79,48,0,48,18,82,18]],[[0],[78,95,92,53,0,53,89,119,102],[95,112,109,144,197,214,211,172,119,172,208,238,221,168,143,160,143]],[[0],[64,0,64,34,82,34,3,35,78],[68,111,143,112,143,129,161,146,82,146,157,164,116,126,117,160,96]],119,82⟩,⟨33,20,-16,-16,[32,65],[],[[0,80,160,400,480,400,160,80,0],[480,400,141,80,0,80,160,400,480]],[[0,80,160,400,432,400,160,80,0],[432,352,112,32,0,32,112,352,432]],[[0],[0,80,160,400,480,400,160,80,0],[480,560,640,880,960,880,800,560,480,560,800,880,960,880,640,560,480]],[[0],[0,80,160,400,432,400,160,80,0],[432,512,592,832,864,832,752,512,432,512,752,832,864,832,592,512,432]],480,432⟩,⟨34,16,-16,-16,[33,67],[],[[0,64,128,64,85,64,128,64,0],[128,64,0,64,43,64,0,64,128]],[[0,64,128,64,59,64,128,64,0],[128,64,0,64,69,64,0,64,128]],[[0],[0,64,128,64,85,64,128,64,0],[128,192,256,192,213,192,256,192,128,192,256,192,213,192,256,192,128]],[[0],[0,64,128,64,59,64,128,64,0],[128,192,256,192,187,192,256,192,128,192,256,192,187,192,256,192,128]],128,128⟩,⟨35,24,-16,-16,[34,69],[],[[0,96,192,480,384,312,106,96,0],[480,384,264,168,96,0,96,384,480]],[[24,120,216,336,312,336,216,120,0],[312,216,96,0,24,0,96,216,312]],[[0],[0,96,192,480,384,312,106,96,0],[480,576,672,960,864,792,696,576,480,576,864,960,864,792,586,576,480]],[[0],[24,120,216,336,312,336,216,120,0],[336,432,528,648,624,648,552,432,336,432,552,648,624,648,528,432,312]],480,336⟩,⟨36,12,0,0,[35],[71],[[0,48,192,432,768,1200,1728,2352,3072]],[[0,48,192,432,768,1200,1728,2352,3072]],[[0],[0,48,192,432,768,1200,1728,2352,3072]],[[0],[0,48,192,432,768,1200,1728,2352,3072]],0,0⟩,⟨37,36,-16,-16,[36,73],[],[[0,1840,1984,2032,2048,2032,1984,1840,1984],[0,720,576,528,512,528,576,720,864]],[[2023,1879,2023,1999,2087,2071,2023,1879,0],[352,208,64,16,0,88,64,208,64]],[[0],[0,1840,1984,2032,2048,2032,1984,1840,1984],[0,1840,2560,2704,2752,2768,2752,2704,2560,2704,2848,2896,2912,2896,2848,2704,2848]],[[0],[2023,1879,2023,1999,2087,2071,2023,1879,0],[2375,2231,2375,2351,2439,2423,2375,2231,2087,2231,2207,2295,2279,2231,2087,1943,64]],2560,2087⟩,⟨38,18,-16,-16,[37,75],[],[[0,72,144,72,121,72,144,72,0],[144,72,0,72,23,72,0,72,144]],[[18,72,144,72,144,72,144,72,0],[144,72,0,72,0,72,0,72,126]],[[0],[0,72,144,72,121,72,144,72,0],[144,216,288,216,265,216,288,216,144,216,288,216,265,216,288,216,144]],[[0],[18,72,144,72,144,72,144,72,0],[162,216,288,216,288,216,288,216,144,216,270,216,270,216,270,198,126]],144,144⟩,⟨39,24,-16,-16,[38,77],[],[[0,96,192,480,768,480,192,96,0],[768,672,317,96,0,96,384,672,768]],[[0,96,192,480,768,480,192,96,0],[768,672,302,96,0,96,384,672,768]],[[0],[0,96,192,480,768,480,192,96,0],[768,864,960,1248,1536,1440,1152,864,768,864,1152,1440,1536,1248,960,864,768]],[[0],[0,96,192,480,768,480,192,96,0],[768,864,960,1248,1536,1440,1152,864,768,864,1152,1440,1536,1248,960,864,768]],768,768⟩,⟨40,16,-16,0,[39],[79],[[4096,3136,2304,1600,1024,576,256,64,0]],[[0,64,256,576,1024,1600,2304,3136,4096]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[0,64,256,576,1024,1600,2304,3136,4096]],0,0⟩]
set_option maxRecDepth 200000 in
private def c40a_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(0,1),(11,0)],[(12,0)],[(1,1),(13,0)],[(14,0)],[(2,1),(15,0)],[(16,0)],[(3,1),(17,0)],[(18,0)],[(4,1),(19,0)],[(20,0)],[(5,1),(21,0)],[(0,2),(22,0)],[(6,1),(23,0)],[(24,0)],[(1,2),(7,1),(25,0)],[(26,0)],[(8,1),(27,0)],[(2,2),(28,0)],[(9,1),(29,0)],[],[(3,2),(10,1)],[],[(0,3),(11,1)],[(4,2)],[(12,1)],[],[(1,3),(5,2),(13,1)],[],[(14,1)],[(6,2)],[(2,3),(15,1)],[],[(7,2),(16,1)],[(0,4)],[(3,3),(17,1)],[(8,2)],[(18,1)],[],[],[],[(20,1)],[(10,2)],[(5,3),(21,1)],[(2,4)],[(0,5),(11,2),(22,1)],[],[(6,3),(23,1)],[(12,2)],[(3,4),(24,1)],[],[],[],[(26,1)],[(4,3),(14,2)],[(8,3),(27,1)],[(0,6)],[(2,5),(15,2),(28,1)],[],[],[(16,2)]]
private def c40a_domMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40a_ok_s1 : checkS1 c40a_pins 1 (-1) c40a_rows1 c40a_cols1 c40a_forbMs c40a_domMs c40a_bands1 c40a_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40a_ok_tot : (decide (sumI c40a_rows1 + sumI c40a_cols1 + sumElem (fun b => b.mX + b.mY) c40a_bands1 < 1 * (4 * (298864 + 1)))) = true := by rfl

private theorem c40a_kill (q : Bij81) (ob : ObeysPins c40a_pins q.f)
    (hforb : ∀ i,i < 81 → (nthD c40a_forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (298864 + 1) :=
  kill_by_S1 c40a_ok_s1 (of_decide_eq_true c40a_ok_tot) (by decide) q ob hforb

private def c40b1_pins : List (Nat × Nat) := [(35,1),(39,74),(59,0),(71,80),(79,8)]
private def c40b1_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,299865659976204043681534,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def c40b1_rows1 : List Int := [0,1280,1744,3024,2144,5886,2224,3847,1551,6493,-5586,12172,-5112,6512,9527,9502,-6875,14324,-5180,10784,8790,6923,-6338,17067,4659,7706,9443,14345,-8770,9504,-3554,13326,9438,6380,11665,73400,-2066,8060,9342,57760,0,18878,0,11316,15836,1241,0,19114,2224,13915,3502,12487,0,19063,6560,18193,5038,1678,0,114944,0,2158,15402,13600,6567,19386,0,11311,3929,20340,0,110336,0,3758,16583,13120,6574,20274,0,102656,9446]
private def c40b1_cols1 : List Int := [0,0,29492,22916,20946,22922,29534,42379,0,42314,25216,15287,10180,8664,10176,15287,25233,42321,29501,15287,7280,3656,2592,3656,7280,15288,29498,22907,10176,3656,1296,648,1296,3656,10176,22907,20903,8664,2592,648,0,648,2592,8664,20912,22907,10176,3656,1296,648,1296,3656,10176,22916,29576,15287,7280,3656,2592,3656,7280,15288,29573,42277,25231,15287,10176,8664,10176,15287,25248,42284,62279,42286,0,22907,20938,22914,29744,42290,0]
set_option maxRecDepth 200000 in
private def c40b1_bands1 : List Band1 := [⟨6,4,-88,-86,[5,11,17,23,29,41,47,53,65,77],[59,71,35],[[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64]],[[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16]],[[0],[0,8,16,24,32,40,48,56,64],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512,520,528,536,544,552,560,568,576],[0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512,520,528,536,544,552,560,568,576,584,592,600,608,616,624,632,640]],[[0],[0,2,4,6,8,10,12,14,16],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160]],352,86⟩,⟨8,8,-48,-44,[7,15,23,31,47,55,63],[71,79,39],[[0,1027,810,1066,970,1066,991,1035,9],[30,0,69,39,108,78,123,118,162],[1708,1638,1326,366,0,473,1542,1760,1175],[168,175,182,214,0,253,162,268,300],[4595,4448,2958,859,0,811,2809,4592,4752],[1351,1332,1390,424,0,553,1444,1476,1483],[0,7,15,47,54,86,68,100,132]],[[10,992,928,1027,935,1031,967,992,0],[65,0,84,94,119,129,154,138,204],[1595,1530,1475,505,0,622,1715,1740,1282],[193,202,212,237,0,272,282,307,332],[4504,3908,3011,825,0,947,2970,4592,4347],[1607,1617,1642,669,0,699,1642,1617,1682],[0,9,19,44,47,79,89,114,139]],[[0],[0,1027,810,1066,970,1066,991,1035,9],[30,1057,1027,1096,1066,1135,1105,1174,1145,1189,1184,1228,1184,1228,1153,1197,171],[1738,2765,2735,2804,2774,2843,2813,2882,2853,2897,2892,2936,2895,2936,2934,2905,2949,2944,2988,2944,2988,2913,2957,2372,1346],[1906,2933,2940,2972,2979,3011,3018,3050,3057,3065,3096,3104,3135,3143,3150,3182,3189,3197,3204,3236,3204,3236,3234,3241,3249,3256,3288,3256,3288,3225,3257,2672,1646],[6501,7528,7535,7567,7574,7606,7613,7645,7652,7685,7692,7724,7731,7763,7770,7802,7809,7817,7848,7856,7887,7895,7902,7934,7941,7949,7956,7988,7956,7988,7986,7993,8001,8008,8040,8008,8040,7977,8009,7424,6398],[7852,8879,8886,8918,8925,8957,8964,8996,9004,9036,9043,9075,9082,9114,9121,9153,9161,9192,9200,9207,9239,9246,9278,9285,9293,9324,9332,9363,9371,9378,9410,9417,9425,9432,9464,9471,9464,9471,9469,9477,9484,9516,9523,9516,9523,9485,9492,8907,7881],[7852,8879,8886,8918,8926,8957,8965,8996,9004,9036,9043,9075,9083,9114,9122,9153,9161,9192,9200,9208,9239,9247,9278,9286,9293,9325,9332,9364,9371,9379,9410,9418,9449,9457,9464,9496,9503,9511,9542,9550,9557,9564,9596,9603,9596,9603,9602,9609,9616,9648,9655,9648,9655,9617,9624,9039,8013]],[[0],[10,992,928,1027,935,1031,967,992,0],[75,1057,993,1092,1086,1111,1121,1146,1156,1196,1165,1231,1169,1235,1171,1196,204],[1670,2652,2588,2687,2681,2706,2716,2772,2797,2807,2832,2826,2851,2861,2886,2911,2936,2946,2971,2950,2975,2911,2936,2478,1486],[1863,2845,2854,2880,2889,2899,2924,2965,2990,3000,3025,3034,3044,3069,3079,3104,3129,3139,3164,3173,3183,3208,3218,3243,3268,3278,3303,3282,3307,3243,3268,2810,1818],[6367,7349,7358,7384,7393,7403,7428,7469,7494,7504,7529,7538,7548,7573,7583,7608,7633,7643,7668,7677,7687,7712,7722,7747,7772,7782,7807,7786,7811,7810,7835,7860,7870,7895,7874,7899,7835,7860,7615,7157,6165],[7974,8956,8966,8991,9001,9026,9035,9076,9101,9111,9136,9146,9171,9180,9190,9215,9240,9250,9275,9285,9310,9319,9329,9354,9379,9389,9414,9424,9449,9428,9453,9467,9477,9502,9512,9537,9516,9541,9517,9542,9552,9577,9556,9581,9517,9542,9297,8839,7847],[7974,8956,8966,8991,9001,9026,9035,9076,9101,9111,9136,9146,9171,9180,9190,9215,9240,9250,9275,9285,9310,9319,9329,9354,9379,9389,9414,9424,9449,9458,9468,9493,9518,9528,9553,9563,9588,9567,9592,9606,9616,9641,9651,9676,9655,9680,9656,9681,9691,9716,9695,9720,9656,9681,9436,8978,7986]],9293,9329⟩,⟨9,12,-56,-54,[8,17,26,44,53,62,80],[71,35],[[0,1699,1683,1730,1730,1730,1683,1699,9],[384,251,344,187,0,197,265,217,225],[314,266,30,226,235,187,0,129,156],[810,607,771,386,0,393,692,644,609],[2379,2374,2061,685,0,658,1846,2256,2264],[702,19,662,368,136,364,583,0,487],[345,276,136,258,266,218,0,139,187]],[[10,1664,1583,1695,1695,1695,1583,1664,0],[317,235,286,121,0,317,317,317,317],[231,149,0,231,231,231,13,151,231],[609,431,593,420,0,432,570,412,609],[2055,2055,1822,617,0,613,1767,2055,2055],[351,303,351,263,0,265,326,303,351],[196,148,4,196,196,196,0,148,196]],[[0],[0,1699,1683,1730,1730,1730,1683,1699,9],[384,2083,2067,2114,2114,2114,2074,2083,2027,2043,1995,1995,1955,1964,1916,1924,234],[698,2397,2381,2428,2428,2428,2388,2397,2349,2357,2309,2318,2270,2278,2230,2239,2190,2199,2151,2159,2111,2120,2072,2080,390],[1508,3207,3191,3238,3238,3238,3199,3207,3159,3168,3120,3128,3080,3089,3041,3049,3001,3010,2962,2970,2922,2931,2883,2891,2843,2851,2803,2812,2764,2772,2724,2689,999],[3887,5586,5581,5617,5617,5617,5612,5586,5581,5547,5542,5507,5502,5502,5463,5471,5424,5432,5384,5392,5345,5353,5305,5313,5266,5274,5226,5234,5187,5195,5147,5155,5107,5115,5068,5076,5028,5036,4988,4953,3263],[4589,6288,6283,6319,6319,6319,6314,6288,6283,6249,6244,6209,6204,6204,6165,6173,6126,6134,6086,6094,6047,6055,6007,6015,5968,5976,5928,5936,5889,5897,5849,5857,5809,5817,5770,5778,5730,5738,5690,5698,5651,5659,5611,5619,5571,5536,5475,5440,3750],[4934,6633,6628,6664,6664,6664,6659,6633,6628,6594,6589,6554,6549,6549,6510,6518,6471,6479,6431,6439,6392,6400,6352,6360,6313,6321,6273,6281,6234,6242,6194,6202,6155,6163,6115,6123,6076,6084,6036,6044,5996,6004,5957,5965,5917,5925,5877,5885,5838,5846,5798,5806,5758,5723,5662,5627,3937]],[[0],[10,1664,1583,1695,1695,1695,1583,1664,0],[327,1981,1900,2012,2012,2012,1981,1981,2012,2012,2012,2012,2012,2012,1981,1981,317],[558,2212,2131,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2243,2212,2212,548],[1167,2821,2740,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2852,2821,2821,1157],[3222,4876,4876,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4907,4876,4876,3212],[3573,5227,5227,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5258,5227,5227,3563],[3769,5423,5423,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5454,5423,5423,3759]],6234,5454⟩,⟨10,8,-48,-44,[9,19,29,49,69],[59,79,39],[[0,369,388,292,372,369,388,374,9],[0,368,1348,1710,2079,2734,3321,3425,3580],[0,587,1207,1239,1973,2952,3321,4851,4848],[232,264,224,328,0,312,177,328,347],[141,160,64,32,0,32,128,224,256]],[[9,401,420,318,337,323,420,400,0],[0,512,845,1458,1436,1964,2133,2031,2050],[0,392,506,897,1452,1844,2356,4056,4075],[345,364,344,363,0,364,344,363,382],[270,250,128,32,0,32,128,288,307]],[[0],[0,369,388,292,372,369,388,374,9],[0,369,1348,1717,2079,2734,3321,3690,3794,3949,3968,3872,3952,3949,3968,3954,3589],[0,587,1348,1935,2555,2952,3321,4851,5220,6199,6568,6930,7585,8172,8541,8645,8800,8819,8816,8803,8800,8819,8816,8802,8437],[232,819,1580,2167,2787,3184,3553,5083,5452,6431,6800,7162,7817,8404,8773,8877,9032,9064,9083,9128,9147,9144,9131,9128,9147,9166,9163,9150,9147,9166,9163,9149,8784],[373,960,1721,2308,2928,3325,3694,5224,5593,6572,6941,7303,7958,8545,8914,9018,9173,9205,9224,9269,9288,9307,9304,9291,9288,9320,9352,9384,9403,9400,9387,9384,9403,9422,9419,9406,9403,9422,9419,9405,9040]],[[0],[9,401,420,318,337,323,420,400,0],[9,521,913,1467,1859,1973,2365,2534,2553,2451,2470,2456,2553,2533,2470,2450,2050],[9,521,913,1467,1859,2251,2365,4065,4577,4969,5523,5915,6029,6421,6590,6609,6628,6526,6545,6609,6628,6608,6545,6525,6125],[354,866,1258,1812,2204,2596,2710,4410,4922,5314,5868,6260,6374,6766,6935,6954,6973,6992,6972,6991,6973,6992,6972,6991,7010,6992,6972,6991,7010,6990,6927,6907,6507],[624,1136,1528,2082,2474,2866,2980,4680,5192,5584,6138,6530,6644,7036,7205,7224,7243,7262,7242,7261,7243,7262,7242,7261,7280,7299,7279,7298,7280,7299,7279,7298,7317,7299,7279,7298,7317,7297,7234,7214,6814]],9288,7242⟩,⟨11,20,-56,-56,[10,21,32,43,54,65,76],[],[[0,3827,4003,4003,4003,4003,4003,3827,9],[0,176,176,64,176,64,176,176,0],[0,131,116,131,131,131,131,131,24],[528,357,121,528,422,482,0,296,528],[14,256,256,208,0,208,256,256,23],[1958,1958,1813,614,0,602,1751,1958,1958],[0,371,371,291,291,291,371,371,9]],[[9,3792,3968,3968,3968,3968,3968,3792,0],[0,176,176,63,139,63,176,176,0],[29,144,129,136,0,144,144,144,36],[427,130,35,428,277,428,0,137,428],[57,257,257,208,0,208,257,256,80],[1811,1811,1731,521,0,525,1695,1810,1811],[10,337,337,257,256,257,337,336,0]],[[0],[0,3827,4003,4003,4003,4003,4003,3827,9],[0,3827,4003,4179,4179,4179,4179,4179,4179,4179,4179,4179,4179,4179,4003,3827,9],[0,3827,4003,4179,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4310,4203,4027,3851,33],[528,4355,4531,4707,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4838,4731,4555,4379,561],[542,4369,4611,4787,4963,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,5094,4987,4811,4635,4402,584],[2500,6327,6569,6745,6921,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,7052,6945,6769,6593,6360,2542],[2500,6327,6698,6940,7116,7292,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7423,7316,7140,6964,6731,6369,2551]],[[0],[9,3792,3968,3968,3968,3968,3968,3792,0],[9,3792,3968,4144,4144,4144,4144,4144,4144,4144,4144,4144,4144,4144,3968,3792,0],[38,3821,3997,4173,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4288,4180,4004,3828,36],[465,4248,4424,4600,4715,4715,4715,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4608,4432,4256,464],[522,4305,4505,4681,4857,4972,4972,4972,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4973,4972,4864,4688,4512,4336,544],[2333,6116,6316,6492,6668,6783,6783,6783,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6784,6783,6675,6499,6323,6147,2355],[2343,6126,6453,6653,6829,7005,7120,7120,7120,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7121,7120,7119,7011,6835,6659,6483,6147,2355]],7423,7121⟩,⟨12,8,-32,-30,[11,23,47],[59,71,35],[[733,106,221,328,195,304,0,48,3],[1484,1324,972,684,345,300,140,44,0],[1484,1324,972,684,460,300,140,44,0]],[[622,657,0,894,741,883,410,627,595],[1408,1248,960,672,448,288,192,160,0],[1408,1120,832,608,448,288,192,160,0]],[[0],[733,106,221,328,195,304,0,48,3],[2217,2057,1705,1812,1679,1788,1628,1532,1487,1327,975,687,348,304,143,48,3],[3701,3541,3381,3296,3163,3272,3112,3016,2971,2811,2651,2299,2011,1788,1628,1532,1487,1327,975,687,463,304,143,48,3]],[[0],[622,657,0,894,741,883,410,627,595],[2030,2065,1905,2302,2149,2291,2131,2035,2003,1843,1555,1267,1043,883,787,755,595],[3438,3473,3313,3710,3557,3699,3539,3443,3411,3251,2963,2675,2451,2291,2195,2163,2003,1843,1555,1267,1043,947,915,755,595]],1500,2163⟩,⟨13,24,-48,-48,[12,25,38,51,64,77],[],[[0,3715,3832,3784,3784,3784,3832,3715,9],[123,173,173,10,173,0,173,164,123],[807,857,714,612,0,627,654,857,809],[307,257,75,307,159,307,0,233,307],[0,356,356,260,298,260,356,356,31],[2246,2283,1803,578,0,557,1803,2283,2283]],[[10,3681,3793,3750,3750,3750,3793,3681,0],[121,163,162,7,162,0,162,162,120],[828,890,744,647,0,656,718,890,847],[481,16,273,482,317,482,230,0,482],[10,359,359,261,263,263,359,357,0],[2251,2250,1770,601,0,590,1770,2250,2250]],[[0],[0,3715,3832,3784,3784,3784,3832,3715,9],[123,3838,3955,4005,4005,3957,4005,4005,4005,3996,4005,3957,4005,3996,3955,3838,132],[930,4645,4762,4812,4862,4862,4814,4862,4862,4862,4862,4862,4814,4862,4862,4862,4853,4862,4814,4862,4853,4812,4764,4647,941],[1237,4952,5069,5119,5169,5169,5121,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5169,5121,5169,5160,5119,5071,4954,1248],[1237,4952,5308,5425,5475,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5525,5516,5475,5427,5310,4985,1279],[3483,7198,7554,7671,7721,7771,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7808,7799,7758,7710,7593,7268,3562]],[[0],[10,3681,3793,3750,3750,3750,3793,3681,0],[131,3802,3914,3956,3955,3913,3955,3956,3955,3955,3955,3912,3955,3955,3913,3801,120],[959,4630,4742,4804,4846,4845,4803,4845,4846,4845,4846,4845,4803,4845,4846,4845,4845,4845,4802,4845,4845,4803,4760,4648,967],[1440,5111,5223,5285,5327,5326,5286,5328,5327,5328,5327,5328,5328,5328,5327,5328,5328,5328,5328,5328,5327,5327,5328,5327,5327,5327,5285,5327,5327,5285,5242,5130,1449],[1450,5121,5470,5582,5644,5686,5686,5685,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5687,5686,5686,5687,5686,5686,5686,5684,5686,5686,5684,5642,5599,5487,5130,1449],[3701,7372,7721,7833,7895,7937,7937,7936,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7938,7937,7937,7938,7937,7937,7937,7937,7937,7937,7937,7937,7936,7936,7936,7936,7936,7936,7934,7892,7849,7737,7380,3699]],7808,7938⟩,⟨14,12,-40,-40,[13,27,41,55,69],[],[[0,394,384,288,352,288,384,394,9],[521,317,489,243,0,339,511,480,489],[2222,2265,2049,770,0,711,1941,2254,2244],[69,80,90,42,0,10,58,69,80],[4026,4036,2775,926,0,929,2646,4025,4015]],[[10,386,375,278,318,278,375,384,0],[247,212,228,183,0,192,201,210,258],[2202,2191,2040,758,0,699,1980,2165,2175],[94,47,37,21,11,0,9,57,31],[3966,3956,2783,983,0,983,2747,3930,3939]],[[0],[0,394,384,288,352,288,384,394,9],[521,915,905,883,873,809,905,915,895,883,873,832,895,905,874,883,498],[2743,3137,3180,3170,3148,3138,3127,3170,3180,3160,3149,3138,3117,3160,3170,3159,3148,3127,3117,3149,3159,3149,3137,3127,2742],[2812,3206,3249,3260,3270,3260,3238,3239,3250,3260,3270,3250,3239,3229,3240,3250,3260,3249,3238,3218,3229,3240,3250,3239,3228,3217,3218,3229,3239,3229,3217,3207,2822],[6838,7232,7275,7286,7296,7306,7296,7274,7276,7286,7296,7306,7286,7275,7266,7276,7286,7296,7285,7274,7255,7266,7276,7286,7275,7264,7253,7255,7265,7275,7265,7254,7243,7243,7254,7264,7254,7244,7232,7222,6837]],[[0],[10,386,375,278,318,278,375,384,0],[257,633,622,614,603,558,622,631,603,644,633,567,576,585,633,642,258],[2459,2835,2824,2816,2805,2794,2824,2833,2822,2846,2835,2824,2778,2787,2835,2844,2833,2819,2808,2742,2751,2798,2808,2817,2433],[2553,2929,2918,2910,2899,2888,2918,2927,2916,2940,2929,2918,2872,2881,2929,2938,2927,2913,2902,2856,2845,2892,2902,2911,2876,2865,2839,2828,2855,2865,2874,2848,2464],[6519,6895,6885,6876,6866,6855,6884,6893,6883,6906,6896,6885,6874,6848,6895,6904,6894,6883,6869,6858,6812,6859,6868,6877,6867,6852,6841,6795,6822,6832,6841,6850,6815,6804,6778,6785,6795,6804,6813,6787,6403]],7255,6812⟩,⟨15,16,-40,-40,[14,29,44,74],[59],[[55,0,3,12,59,6,3,0,64],[0,0,5,5,5,5,9645,9709,9656],[66,63,60,7,54,0,64,11,58],[659,502,652,228,0,307,657,593,539]],[[103,39,42,6,64,0,42,42,94],[0,0,0,0,0,0,42,106,42],[103,39,83,19,64,0,64,42,106],[452,340,474,262,0,256,441,419,483]],[[0],[55,0,3,12,59,6,3,0,64],[55,55,60,60,60,60,9700,9764,9711,9712,9721,9768,9715,9712,9709,9773,9720],[121,121,126,126,126,126,9766,9830,9827,9824,9787,9834,9831,9828,9775,9839,9836,9833,9780,9827,9774,9837,9784,9831,9778],[780,780,785,785,785,785,10425,10489,10486,10483,10479,10493,10490,10487,10484,10498,10495,10492,10488,10486,10433,10496,10493,10490,10437,10484,10431,10494,10441,10488,10435,10371,10317]],[[0],[103,39,42,6,64,0,42,42,94],[103,103,103,103,103,103,145,209,145,148,112,170,106,148,148,200,136],[206,206,206,206,206,206,248,312,248,292,228,273,209,273,251,315,251,283,219,276,212,264,254,306,242],[658,658,680,680,680,680,700,764,722,786,722,766,702,753,731,795,731,789,725,757,693,756,734,798,734,780,716,759,695,747,737,789,725]],10433,693⟩,⟨16,16,-40,-24,[15,31,47,63],[79],[[178,118,69,61,59,12,15,0,55],[178,114,80,119,55,110,49,0,51],[214,150,105,156,92,61,86,0,91],[178,114,153,119,55,110,50,0,51]],[[213,138,74,58,74,17,5,0,64],[213,149,144,139,75,139,64,0,64],[213,138,74,138,74,69,64,0,64],[213,149,144,138,74,138,64,0,64]],[[0],[178,118,69,61,59,12,15,0,55],[356,296,258,297,237,288,228,179,233,169,135,174,110,165,104,55,106],[570,510,472,512,452,502,453,393,447,387,349,389,328,379,330,270,324,260,226,265,201,256,195,146,197],[748,688,723,690,630,680,631,655,625,572,612,567,506,557,508,532,502,449,489,443,380,434,384,409,375,315,366,316,256,307,247,197,248]],[[0],[213,138,74,58,74,17,5,0,64],[426,362,357,352,288,352,277,213,277,213,208,203,139,203,128,64,128],[639,575,570,565,501,565,490,426,490,426,421,416,352,416,341,277,341,277,272,267,203,267,192,128,192],[852,788,783,778,714,778,714,709,703,639,703,629,565,629,565,560,554,490,554,480,416,480,416,411,405,341,405,331,267,331,256,192,256]],380,565⟩,⟨17,32,-32,-32,[16,33,50,67],[],[[0,4162,4523,4523,4523,4523,4523,4162,8],[0,313,282,313,313,313,282,313,9],[0,1139,1130,1139,1059,1139,1139,1139,9],[119,2,0,128,119,128,0,2,128]],[[10,4128,4496,4496,4490,4496,4496,4128,0],[10,236,198,229,236,236,205,236,0],[10,1104,825,1104,1024,1104,825,1104,0],[128,128,0,128,128,128,0,128,128]],[[0],[0,4162,4523,4523,4523,4523,4523,4162,8],[0,4162,4523,4836,4836,4836,4836,4836,4836,4836,4836,4836,4836,4836,4532,4171,17],[0,4162,5301,5662,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5975,5671,5310,4180,26],[119,4281,5420,5781,6094,6094,6094,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,6103,5799,5438,4308,154]],[[0],[10,4128,4496,4496,4490,4496,4496,4128,0],[20,4138,4506,4732,4732,4726,4732,4732,4732,4732,4732,4732,4732,4732,4496,4128,0],[30,4148,5242,5610,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5836,5600,5232,4128,0],[158,4276,5370,5738,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5964,5728,5360,4256,128]],6103,5964⟩,⟨18,12,-16,-14,[17,53],[71,35],[[21,30,78,126,78,101,53,5,0],[126,121,73,25,48,0,48,96,105]],[[63,111,130,303,159,96,48,0,48],[303,255,192,48,0,48,192,240,288]],[[0],[21,30,78,126,78,101,53,5,0],[147,156,204,252,247,227,222,174,126,174,222,231,197,206,158,110,105]],[[0],[63,111,130,303,159,96,48,0,48],[366,414,433,606,558,495,351,303,351,495,543,591,447,384,336,288,336]],126,303⟩,⟨19,36,-32,-32,[18,37,56,75],[],[[0,3714,3867,3819,3853,3819,3867,3714,8],[14,9,28,9,28,0,28,14,28],[0,691,548,691,547,691,548,691,9],[80,66,75,66,63,66,0,56,85]],[[9,3680,3825,3777,3818,3777,3825,3680,0],[24,0,17,0,0,0,24,9,24],[10,656,513,656,512,656,513,656,0],[53,39,53,39,0,39,18,33,63]],[[0],[0,3714,3867,3819,3853,3819,3867,3714,8],[14,3728,3881,3876,3895,3876,3895,3876,3895,3881,3895,3867,3895,3881,3895,3742,36],[14,3728,4419,4572,4567,4586,4567,4586,4567,4586,4572,4586,4572,4586,4572,4586,4572,4586,4572,4586,4572,4586,4433,3751,45],[94,3808,4499,4652,4647,4666,4652,4666,4652,4666,4652,4666,4652,4671,4652,4671,4652,4671,4657,4671,4657,4671,4657,4671,4657,4671,4657,4671,4657,4671,4518,3836,130]],[[0],[9,3680,3825,3777,3818,3777,3825,3680,0],[33,3704,3849,3825,3842,3825,3849,3825,3849,3834,3849,3827,3849,3834,3849,3704,24],[43,3714,4360,4505,4481,4505,4481,4505,4481,4505,4490,4505,4490,4505,4490,4505,4490,4505,4490,4505,4490,4505,4360,3704,24],[96,3767,4413,4558,4544,4558,4544,4558,4544,4558,4544,4568,4544,4568,4544,4568,4544,4568,4553,4568,4553,4568,4553,4568,4553,4568,4553,4568,4553,4568,4423,3767,87]],4652,4544⟩,⟨20,16,-16,-12,[19],[59,79,39],[[4096,3136,2304,1600,1024,576,256,64,0]],[[2304,1600,1024,576,256,64,0,64,256]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[2304,1600,1024,576,256,64,0,64,256]],0,0⟩,⟨21,24,-24,-24,[20,41,62],[],[[521,429,141,13,109,0,145,433,529],[509,417,129,0,96,37,133,421,517],[412,476,188,92,0,96,192,480,421]],[[536,431,143,6,80,0,163,439,526],[517,425,137,0,61,49,145,433,520],[456,488,201,96,0,88,184,472,459]],[[0],[521,429,141,13,109,0,145,433,529],[1030,938,846,558,618,558,654,942,1038,946,658,530,626,566,854,950,1046],[1442,1506,1414,1322,1034,1126,1222,1510,1451,1514,1422,1134,1039,1134,1422,1518,1459,1522,1234,1138,1047,1334,1430,1526,1467]],[[0],[536,431,143,6,80,0,163,439,526],[1053,961,856,568,597,585,681,969,1056,951,663,526,600,596,872,959,1046],[1509,1541,1449,1344,1057,1141,1237,1525,1512,1544,1439,1152,1057,1153,1441,1528,1515,1534,1247,1142,1068,1344,1431,1518,1505]],1039,1057⟩,⟨22,20,-24,-24,[21,43,65],[],[[280,303,103,23,0,23,103,303,288],[302,279,80,0,23,46,126,325,311],[506,520,320,80,0,80,289,529,552]],[[287,319,120,39,0,40,120,318,279],[319,286,87,7,39,0,80,278,318],[559,519,320,80,0,80,320,518,551]],[[0],[280,303,103,23,0,23,103,303,288],[582,605,582,383,303,326,406,605,628,614,414,334,349,429,628,614,599],[1088,1111,1125,1102,903,832,912,1111,1134,1157,1134,935,855,935,1134,1157,1180,1166,966,886,958,1157,1180,1166,1151]],[[0],[287,319,120,39,0,40,120,318,279],[606,638,605,406,326,359,439,637,605,637,438,357,318,398,596,636,597],[1165,1197,1164,1124,925,918,998,1196,1164,1196,1156,957,877,957,1155,1195,1156,1188,989,908,916,1114,1154,1187,1148]],855,877⟩,⟨23,44,-24,-24,[22,45,68],[],[[0,4050,4285,4311,4242,4311,4285,4050,8],[0,1811,1741,1768,1784,1768,1741,1811,9],[0,1027,851,984,888,984,851,1027,9]],[[10,4016,4251,4277,4208,4277,4251,4016,0],[10,1776,1707,1733,1749,1733,1707,1776,0],[9,992,816,949,853,949,816,992,0]],[[0],[0,4050,4285,4311,4242,4311,4285,4050,8],[0,4050,5861,6096,6122,6053,6122,6096,6079,6096,6122,6053,6122,6096,5861,4059,17],[0,4050,5861,6888,7123,7149,7080,7149,7123,7106,7123,7149,7080,7149,7123,7106,7123,7149,7080,7149,7123,6888,5870,4068,26]],[[0],[10,4016,4251,4277,4208,4277,4251,4016,0],[20,4026,5792,6027,6053,5984,6053,6027,6010,6027,6053,5984,6053,6027,5792,4016,0],[29,4035,5801,6784,7019,7045,6976,7045,7019,7002,7019,7045,6976,7045,7019,7002,7019,7045,6976,7045,7019,6784,5792,4016,0]],7080,6976⟩,⟨24,16,-8,-8,[23,47],[71],[[0,448,768,704,768,960,1280,1600,2048],[0,320,256,320,512,832,1152,1600,2048]],[[0,387,451,387,451,643,928,1248,1696],[0,285,221,285,349,541,861,1248,1696]],[[0],[0,448,768,704,768,960,1280,1600,2048],[0,448,768,1088,1024,1088,1280,1600,2048,2496,2816,2752,2816,3008,3328,3648,4096]],[[0],[0,387,451,387,451,643,928,1248,1696],[0,387,672,736,672,736,928,1248,1696,2083,2147,2083,2147,2339,2624,2944,3392]],1024,672⟩,⟨25,40,-24,-24,[24,49,74],[],[[0,830,670,786,670,786,642,802,9],[239,95,160,0,117,16,133,16,133],[304,204,320,160,0,81,241,98,214]],[[10,779,572,763,635,763,619,779,0],[178,34,99,8,125,0,56,19,141],[335,213,330,160,0,160,320,176,304]],[[0],[0,830,670,786,670,786,642,802,9],[239,1069,925,1025,909,1025,881,1041,897,963,803,919,818,935,818,935,142],[543,1373,1273,1389,1245,1345,1229,1345,1245,1361,1217,1283,1123,1282,1139,1255,1139,1255,1095,1176,1059,1176,1033,1149,356]],[[0],[10,779,572,763,635,763,619,779,0],[188,957,813,941,813,941,797,957,813,920,787,904,782,904,798,920,141],[523,1292,1170,1287,1154,1276,1154,1292,1170,1287,1143,1261,1117,1277,1133,1261,1133,1250,1102,1224,1118,1240,1102,1224,445]],1123,1117⟩,⟨26,24,-24,-24,[25,51,77],[],[[375,375,96,0,0,0,96,384,384],[375,375,96,0,0,0,96,384,384],[672,672,384,96,0,96,175,681,681]],[[411,393,114,18,0,19,115,392,402],[403,385,107,18,0,11,107,385,403],[690,672,384,96,0,96,293,671,682]],[[0],[375,375,96,0,0,0,96,384,384],[750,750,750,471,375,375,471,759,759,759,480,384,384,480,768,768,768],[1422,1422,1422,1422,1143,1047,1143,1431,1431,1431,1431,1152,1056,1152,1440,1440,1440,1440,1161,1065,1161,1449,1449,1449,1449]],[[0],[411,393,114,18,0,19,115,392,402],[814,796,778,500,411,422,518,796,814,796,517,421,404,500,777,795,805],[1504,1486,1468,1450,1172,1112,1208,1486,1504,1486,1468,1189,1094,1190,1467,1485,1496,1478,1199,1103,1171,1448,1466,1477,1487]],1056,1094⟩,⟨27,36,-24,-24,[26,53,80],[],[[139,126,144,0,42,30,174,263,305],[102,144,0,18,6,48,137,281,269],[139,127,37,0,42,30,174,264,306]],[[252,220,151,7,32,0,137,217,242],[220,245,101,32,0,25,105,242,210],[252,218,133,7,32,0,137,217,242]],[[0],[139,126,144,0,42,30,174,263,305],[241,283,270,288,145,187,276,420,408,449,413,323,311,455,544,586,574],[380,422,410,427,415,326,415,559,547,589,576,594,451,594,684,726,714,755,719,629,719,808,850,892,880]],[[0],[252,220,151,7,32,0,137,217,242],[472,497,465,396,252,277,357,494,462,487,361,274,242,379,459,484,452],[724,749,717,683,614,529,609,746,714,739,707,638,494,631,711,736,704,729,603,516,596,676,701,726,694]],451,494⟩,⟨28,24,-16,-16,[27,55],[],[[178,274,370,466,466,370,274,96,0],[466,288,192,96,0,0,96,192,288]],[[9,101,197,293,197,277,181,85,0],[293,208,112,16,96,0,96,192,284]],[[0],[178,274,370,466,466,370,274,96,0],[644,740,836,932,932,836,740,562,466,562,658,754,754,658,562,384,288]],[[0],[9,101,197,293,197,277,181,85,0],[302,394,490,586,501,570,485,389,293,389,485,577,481,561,465,369,284]],466,293⟩,⟨29,56,-16,-16,[28,57],[],[[0,4978,5202,5426,5394,5426,5202,4978,8],[0,2370,2146,1922,1954,1922,2146,2370,8]],[[5168,4944,5168,5392,5360,5392,5168,4944,0],[672,448,224,0,32,0,224,448,224]],[[0],[0,4978,5202,5426,5394,5426,5202,4978,8],[0,4978,7348,7572,7796,7764,7796,7572,7348,7572,7796,7764,7796,7572,7348,4986,16]],[[0],[5168,4944,5168,5392,5360,5392,5168,4944,0],[5840,5616,5840,6064,6032,6064,5840,5616,5392,5616,5840,5808,5840,5616,5392,5168,224]],7348,5392⟩,⟨30,16,-16,-16,[29],[59],[[4096,3136,2304,1600,1024,576,256,64,0]],[[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],0,0⟩,⟨31,60,-16,-16,[30,61],[],[[0,4578,4818,5058,4994,5058,4818,4578,8],[0,2146,1906,1666,1730,1666,1906,2146,8]],[[480,48,480,720,656,720,480,240,0],[720,480,240,0,64,0,240,480,240]],[[0],[0,4578,4818,5058,4994,5058,4818,4578,8],[0,4578,6724,6964,7204,7140,7204,6964,6724,6964,7204,7140,7204,6964,6724,4586,16]],[[0],[480,48,480,720,656,720,480,240,0],[1200,960,1200,1440,1376,1440,1200,960,720,960,1200,1136,1200,960,720,480,240]],6724,720⟩,⟨32,32,-16,-16,[31,63],[],[[34,131,66,35,128,0,42,137,38],[99,0,95,137,9,102,71,6,103]],[[128,0,128,132,219,91,95,27,132],[112,217,149,153,0,112,116,244,116]],[[0],[34,131,66,35,128,0,42,137,38],[133,230,165,226,268,203,233,265,137,234,274,175,239,208,145,240,141]],[[0],[128,0,128,132,219,91,95,27,132],[240,345,277,345,349,436,368,372,244,372,376,463,335,339,271,376,248]],137,244⟩,⟨33,40,-16,-16,[32,65],[],[[15,175,335,810,844,800,320,160,0],[844,684,204,44,0,34,194,669,829]],[[16,176,336,816,961,801,321,160,0],[961,800,320,160,0,145,305,785,945]],[[0],[15,175,335,810,844,800,320,160,0],[859,1019,1179,1654,1688,1644,1484,1004,844,1004,1479,1639,1673,1629,1149,989,829]],[[0],[16,176,336,816,961,801,321,160,0],[977,1137,1297,1777,1922,1762,1601,1121,961,1121,1601,1761,1906,1746,1266,1105,945]],844,961⟩,⟨34,32,-16,-16,[33,67],[],[[0,128,256,128,171,128,256,128,0],[256,128,0,128,85,128,0,128,256]],[[0,128,263,135,215,128,256,128,0],[351,223,0,223,136,216,88,216,351]],[[0],[0,128,256,128,171,128,256,128,0],[256,384,512,384,427,384,512,384,256,384,512,384,427,384,512,384,256]],[[0],[0,128,263,135,215,128,256,128,0],[351,479,614,486,566,486,607,479,351,479,614,486,566,479,607,479,351]],256,351⟩,⟨35,48,-16,-16,[34,69],[],[[15,207,399,653,576,644,384,192,0],[653,461,201,9,77,0,192,446,638]],[[17,209,269,653,550,646,226,192,0],[653,461,199,7,103,0,192,444,636]],[[0],[15,207,399,653,576,644,384,192,0],[668,860,1052,1306,1229,1297,1105,845,653,845,1099,1291,1214,1282,1022,830,638]],[[0],[17,209,269,653,550,646,226,192,0],[670,862,922,1306,1203,1299,1107,845,653,845,1097,1289,1186,1282,862,828,636]],653,653⟩,⟨36,24,0,2,[],[71,35],[],[],[[0]],[[0]],0,(-96)⟩,⟨37,72,-16,-16,[36,73],[],[[0,3714,4002,3954,4130,4098,4002,3714,8],[0,1474,1186,1090,1058,1234,1186,1474,8]],[[576,288,576,672,704,528,576,288,0],[704,416,128,176,0,32,128,416,128]],[[0],[0,3714,4002,3954,4130,4098,4002,3714,8],[0,3714,5188,5476,5428,5604,5572,5476,5188,5476,5428,5604,5572,5476,5188,3722,16]],[[0],[576,288,576,672,704,528,576,288,0],[1280,992,1280,1376,1408,1232,1280,992,704,992,1088,1120,944,992,704,416,128]],5188,704⟩,⟨38,36,-16,-16,[37,75],[],[[5,149,288,144,288,144,288,144,0],[288,144,0,144,0,144,0,139,283]],[[10,154,294,150,287,143,287,143,0],[294,151,7,151,7,144,0,140,284]],[[0],[5,149,288,144,288,144,288,144,0],[293,437,576,432,576,432,576,432,288,432,571,432,571,427,571,427,283]],[[0],[10,154,294,150,287,143,287,143,0],[304,448,588,445,581,445,581,438,294,438,578,434,571,427,571,427,284]],288,294⟩,⟨39,48,-16,-16,[38,77],[],[[15,207,399,975,1551,960,384,192,0],[1551,1359,662,192,0,192,768,1344,1536]],[[16,208,400,976,1552,960,384,192,0],[1552,1360,768,192,0,192,768,1344,1536]],[[0],[15,207,399,975,1551,960,384,192,0],[1566,1758,1950,2526,3102,2910,2319,1743,1551,1743,2319,2895,3087,2496,1920,1728,1536]],[[0],[16,208,400,976,1552,960,384,192,0],[1568,1760,1952,2528,3104,2912,2320,1744,1552,1744,2320,2896,3088,2496,1920,1728,1536]],1551,1552⟩,⟨40,32,0,4,[],[79,39],[],[],[[0]],[[0]],0,(-512)⟩]
set_option maxRecDepth 200000 in
private def c40b1_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[(3,1),(13,0)],[(14,0)],[(4,1),(15,0)],[(16,0)],[(0,3),(1,2),(5,1),(17,0)],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[(0,4),(3,2),(8,1),(23,0)],[(24,0)],[(1,3),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[],[(30,0)],[(12,1),(31,0)],[(6,2),(32,0)],[],[],[(0,5),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,3),(8,2)],[(16,1)],[],[(0,6),(1,4),(5,2),(9,2),(17,1)],[],[(3,3),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,7),(2,4),(11,1),(20,1)],[(4,4)],[(1,5),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,5),(14,2)],[(1,6),(9,3),(25,1)],[(6,4)],[(0,8),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,4),(7,4),(28,1)],[],[],[],[(30,1)],[(8,3),(18,2)],[(12,3),(31,1)],[(4,6)],[(0,9),(6,5),(19,2),(32,1)],[],[],[(2,6),(20,2)]]
private def c40b1_domMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b1_ok_s1 : checkS1 c40b1_pins 2 (-1) c40b1_rows1 c40b1_cols1 c40b1_forbMs c40b1_domMs c40b1_bands1 c40b1_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b1_ok_tot : (decide (sumI c40b1_rows1 + sumI c40b1_cols1 + sumElem (fun b => b.mX + b.mY) c40b1_bands1 < 2 * (4 * (298864 + 1)))) = true := by rfl

private theorem c40b1_kill (q : Bij81) (ob : ObeysPins c40b1_pins q.f)
    (hforb : ∀ i,i < 81 → (nthD c40b1_forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (298864 + 1) :=
  kill_by_S1 c40b1_ok_s1 (of_decide_eq_true c40b1_ok_tot) (by decide) q ob hforb

private def c40b9_pins : List (Nat × Nat) := [(35,9),(39,74),(59,0),(71,80),(79,8)]
private def c40b9_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,299865659976204043681534,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def c40b9_rows1 : List Int := [0,2621440,3571712,6193152,4390912,12002581,4554752,7889913,3242235,13178426,-11424630,25591852,-10441590,13377420,19527966,19351876,-14056803,29376120,-10573323,21533419,18089479,14145027,-12875878,34763829,9591273,15515656,19576388,30021325,-17945462,19759308,-16077686,27327377,19405909,13242400,23949009,150323200,-11162486,16508895,19305446,118292480,0,39133797,0,23483457,32602987,2554917,0,38606544,4554752,28723150,7186127,25599979,0,39316525,12627082,37175421,10331855,-305215,0,235405312,0,1202113,31684674,27571476,13556025,39899101,0,22819354,8059940,42112134,0,225968128,0,7767152,33970685,26996517,13417914,41724435,0,210239488,19667779]
private def c40b9_cols1 : List Int := [0,86835425,60397293,46904755,42773679,46909155,60439135,86892206,0,0,51629759,31248688,20864625,17743872,20843381,31248688,51646768,86870851,60438520,31248688,14909440,7487488,5308416,7487488,14909440,31248688,60397293,46906222,20840448,7487488,2654208,1327104,2654208,7487488,20841915,46935545,42774325,17743872,5308416,1327104,0,1327104,5308416,17743872,42826640,46926790,20840448,7487488,2654208,1327104,2654208,7487488,20841915,47030291,60558966,31248688,14909440,7487488,5308416,7487488,14909440,31248688,60517738,86737807,51629759,31248688,20841915,17743872,20843381,31248688,51646768,86725429,127716679,86668028,0,46904755,42883046,46909155,60917475,86724808,0]
set_option maxRecDepth 200000 in
private def c40b9_bands1 : List Band1 := [⟨6,8192,-86,-88,[5,11,17,23,29,41,47,53,65,77],[59,71,35],[[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144]],[[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976]],[[0],[0,32768,65536,98304,131072,163840,196608,229376,262144],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432,819200,851968,884736,917504,950272,983040,1015808,1048576],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432,819200,851968,884736,917504,950272,983040,1015808,1048576,1081344,1114112,1146880,1179648,1212416,1245184,1277952,1310720],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432,819200,851968,884736,917504,950272,983040,1015808,1048576,1081344,1114112,1146880,1179648,1212416,1245184,1277952,1310720,1343488,1376256,1409024,1441792,1474560,1507328,1540096,1572864],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432,819200,851968,884736,917504,950272,983040,1015808,1048576,1081344,1114112,1146880,1179648,1212416,1245184,1277952,1310720,1343488,1376256,1409024,1441792,1474560,1507328,1540096,1572864,1605632,1638400,1671168,1703936,1736704,1769472,1802240,1835008],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432,819200,851968,884736,917504,950272,983040,1015808,1048576,1081344,1114112,1146880,1179648,1212416,1245184,1277952,1310720,1343488,1376256,1409024,1441792,1474560,1507328,1540096,1572864,1605632,1638400,1671168,1703936,1736704,1769472,1802240,1835008,1867776,1900544,1933312,1966080,1998848,2031616,2064384,2097152],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432,819200,851968,884736,917504,950272,983040,1015808,1048576,1081344,1114112,1146880,1179648,1212416,1245184,1277952,1310720,1343488,1376256,1409024,1441792,1474560,1507328,1540096,1572864,1605632,1638400,1671168,1703936,1736704,1769472,1802240,1835008,1867776,1900544,1933312,1966080,1998848,2031616,2064384,2097152,2129920,2162688,2195456,2228224,2260992,2293760,2326528,2359296],[0,32768,65536,98304,131072,163840,196608,229376,262144,294912,327680,360448,393216,425984,458752,491520,524288,557056,589824,622592,655360,688128,720896,753664,786432,819200,851968,884736,917504,950272,983040,1015808,1048576,1081344,1114112,1146880,1179648,1212416,1245184,1277952,1310720,1343488,1376256,1409024,1441792,1474560,1507328,1540096,1572864,1605632,1638400,1671168,1703936,1736704,1769472,1802240,1835008,1867776,1900544,1933312,1966080,1998848,2031616,2064384,2097152,2129920,2162688,2195456,2228224,2260992,2293760,2326528,2359296,2392064,2424832,2457600,2490368,2523136,2555904,2588672,2621440]],[[0],[0,10622,21244,31866,42488,53110,63732,74354,84976],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928,265550,276172,286794,297416,308038,318660,329282,339904],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928,265550,276172,286794,297416,308038,318660,329282,339904,350526,361148,371770,382392,393014,403636,414258,424880],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928,265550,276172,286794,297416,308038,318660,329282,339904,350526,361148,371770,382392,393014,403636,414258,424880,435502,446124,456746,467368,477990,488612,499234,509856],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928,265550,276172,286794,297416,308038,318660,329282,339904,350526,361148,371770,382392,393014,403636,414258,424880,435502,446124,456746,467368,477990,488612,499234,509856,520478,531100,541722,552344,562966,573588,584210,594832],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928,265550,276172,286794,297416,308038,318660,329282,339904,350526,361148,371770,382392,393014,403636,414258,424880,435502,446124,456746,467368,477990,488612,499234,509856,520478,531100,541722,552344,562966,573588,584210,594832,605454,616076,626698,637320,647942,658564,669186,679808],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928,265550,276172,286794,297416,308038,318660,329282,339904,350526,361148,371770,382392,393014,403636,414258,424880,435502,446124,456746,467368,477990,488612,499234,509856,520478,531100,541722,552344,562966,573588,584210,594832,605454,616076,626698,637320,647942,658564,669186,679808,690430,701052,711674,722296,732918,743540,754162,764784],[0,10622,21244,31866,42488,53110,63732,74354,84976,95598,106220,116842,127464,138086,148708,159330,169952,180574,191196,201818,212440,223062,233684,244306,254928,265550,276172,286794,297416,308038,318660,329282,339904,350526,361148,371770,382392,393014,403636,414258,424880,435502,446124,456746,467368,477990,488612,499234,509856,520478,531100,541722,552344,562966,573588,584210,594832,605454,616076,626698,637320,647942,658564,669186,679808,690430,701052,711674,722296,732918,743540,754162,764784,775406,786028,796650,807272,817894,828516,839138,849760]],1409024,467368⟩,⟨8,16384,-48,-44,[7,15,23,31,47,55,63],[71,79,39],[[109367,2086886,1961054,2169533,1974392,2169533,1960214,2109596,0],[125832,0,208479,82647,291126,198275,373774,378930,456421],[3398705,3228391,2914109,963527,0,1139567,3342535,3569156,2880628],[289623,306735,372271,389382,0,472030,376452,554677,620213],[9374705,8837575,6289804,2006837,0,1905997,5898195,9241695,9884791],[3124447,2902111,3207094,1255113,0,1303407,3372389,3265690,3455037],[0,17111,34223,99759,116870,182406,199517,265053,330589]],[[52315,2031946,1585906,2090417,1917986,2111661,1585906,2030480,0],[150009,0,208480,237715,266950,195399,325421,274171,383892],[2863680,2713671,2779326,811130,0,1047631,3403277,3432512,2663287],[263726,292962,273757,351432,0,409903,390699,468374,497609],[9306137,8480839,5662909,1335417,0,1971148,6245968,9473509,9363093],[3193286,3222521,3251757,1340303,0,1279441,3188375,3119368,3389894],[0,29235,58470,87706,80640,146176,175412,204647,233883]],[[0],[109367,2086886,1961054,2169533,1974392,2169533,1960214,2109596,0],[235199,2212718,2086886,2295365,2169533,2378012,2285161,2460660,2465816,2543307,2548463,2625954,2548463,2625954,2488526,2566017,456421],[3633904,5611423,5485591,5694070,5568238,5776717,5683866,5859365,5864521,5942012,5947168,6024659,5947168,6024659,6029816,6034972,6112463,6117619,6195110,6117619,6195110,6057682,6135173,5446645,3337049],[3923527,5901046,5918158,5983694,6000805,6066341,6083453,6148988,6166100,6231636,6248747,6314283,6331395,6396930,6414042,6479578,6496689,6562225,6579336,6644872,6579336,6644872,6650029,6667140,6732676,6749787,6815323,6749787,6815323,6689850,6755386,6066858,3957262],[13298232,15275751,15292863,15358399,15375510,15441046,15458158,15523693,15540805,15785837,15802949,15868485,15885596,15951132,15968244,16033779,16050891,16116427,16133538,16199074,16216186,16281721,16298833,16364369,16381480,16447016,16464127,16529663,16464127,16529663,16534820,16551931,16617467,16634578,16700114,16634578,16700114,16574641,16640177,15951649,13842053],[16422679,18400198,18417310,18482846,18499957,18565493,18582605,18648140,18665252,18910284,18927396,18992932,19010043,19075579,19092691,19158226,19175338,19240874,19257986,19323522,19340633,19406169,19423281,19488816,19505928,19571464,19588575,19654111,19671223,19736758,19753870,19819406,19836517,19902053,19919164,19984700,19919164,19984700,19989857,20006968,20072504,20089615,20155151,20089615,20155151,20029678,20095214,19406686,17297090],[16422679,18400198,18417310,18482846,18499957,18565493,18582605,18648140,18665252,18910284,18927396,18992932,19010043,19075579,19092691,19158226,19175338,19240874,19257986,19323522,19340633,19406169,19423281,19488816,19505928,19571464,19588575,19654111,19671223,19736758,19753870,19819406,19836517,19902053,19919165,19984700,20001812,20067347,20084459,20149995,20167106,20232642,20249753,20315289,20249753,20315289,20320446,20337557,20403093,20420204,20485740,20420204,20485740,20360267,20425803,19737275,17627679]],[[0],[52315,2031946,1585906,2090417,1917986,2111661,1585906,2030480,0],[202324,2181955,2031946,2240426,2269661,2298897,2328132,2357367,2349376,2415838,2364588,2474309,2385832,2495553,2304651,2414372,383892],[3066004,5045635,4895626,5104106,5133341,5162577,5191812,5585232,5614467,5643703,5672938,5702174,5731409,5760644,5789879,5819115,5848350,5877586,5906821,5898830,5928065,5817649,5846884,5077659,3047179],[3329730,5309361,5338597,5367832,5397068,5426303,5455539,5848958,5878194,5907429,5936665,5965900,5995136,6024371,6053606,6082841,6112077,6141312,6170548,6199783,6229018,6258253,6287489,6316724,6345960,6375195,6404430,6396439,6425674,6315258,6344493,5575268,3544788],[12635867,14615498,14644734,14673969,14703205,14732440,14761676,15155095,15184331,15213566,15242802,15272037,15301273,15330508,15359743,15388978,15418214,15447449,15476685,15505920,15535155,15564390,15593626,15622861,15652097,15681332,15710567,15702576,15731811,15760998,15790233,15819469,15848704,15877939,15869948,15899183,15788767,15818002,15707586,14938361,12907881],[15829153,17808784,17838020,17867255,17896491,17925726,17954962,18348381,18377617,18406852,18436088,18465323,18494559,18523794,18553030,18582265,18611500,18640735,18669971,18699206,18728442,18757677,18786912,18816147,18845383,18874618,18903854,18933089,18962324,18954333,18983568,19012755,19041991,19071226,19100461,19129696,19121705,19150940,19180127,19209363,19238598,19267833,19259842,19289077,19178661,19207896,19097480,18328255,16297775],[15829153,17808784,17838020,17867255,17896491,17925726,17954962,18348381,18377617,18406852,18436088,18465323,18494559,18523794,18553030,18582265,18611500,18640736,18669971,18699206,18728442,18757677,18786913,18816148,18845383,18874618,18903854,18933089,18962325,18991560,19020795,19050030,19079266,19108501,19137737,19166972,19196207,19188216,19217451,19246638,19275874,19305109,19334344,19363579,19355588,19384823,19414010,19443246,19472481,19501716,19493725,19522960,19412544,19441779,19331363,18562138,16531658]],19505928,18786913⟩,⟨9,24576,-54,-56,[8,17,26,44,53,62,80],[71,35],[[109367,3463142,3280835,3474875,3476342,3474875,3280835,3463142,0],[707249,513209,409161,177095,0,484206,630975,593325,279754],[379449,328599,0,328599,328599,303175,18136,223395,277750],[1493682,1167075,1468257,730091,0,779119,1417408,1391983,1164480],[4166132,4166132,3720778,1112710,0,1124858,3640780,4089858,4064433],[1173143,271417,1147719,606383,167144,622421,1096869,0,973140],[335513,237209,186360,284664,284664,259239,0,135510,233814]],[[52315,3408202,3340098,3418469,3419936,3417002,3340098,3406736,0],[216855,148751,210988,199255,196322,197789,199255,0,193389],[392412,271993,1467,383612,380679,377746,0,302308,368946],[1120526,715538,1114659,794334,0,840782,1102926,654575,1097059],[4494056,4491123,4032489,1297122,0,1270012,4051072,4473523,4470590],[805996,707692,800129,577225,0,602934,788396,690092,782530],[344957,246653,1466,336157,333224,330291,0,229054,321491]],[[0],[109367,3463142,3280835,3474875,3476342,3474875,3280835,3463142,0],[816616,4170391,3988084,4182124,4183591,4182124,3988084,4170391,4056467,4105850,4107317,4105850,4068200,4094117,4056467,3742896,279754],[1196065,4549840,4498990,4561573,4563040,4561573,4510723,4549840,4512190,4510723,4498990,4498990,4473566,4473566,4435916,4448141,4422716,4422716,4397292,4383600,4345950,4371867,4334217,4020646,557504],[2689747,6043522,5992672,6055255,6056722,6055255,6031297,6043522,6005872,6018097,5992672,5992672,5967248,5967248,5941823,5941823,5916398,5916398,5890974,5890974,5865549,5865549,5840124,5840124,5814700,5801008,5775583,5789275,5763850,5726200,5498697,5185126,1721984],[6855879,10209654,10209654,10221387,10222854,10222854,10221387,10209654,10209654,10184229,10184229,10158804,10158804,10133380,10133380,10107955,10107955,10082530,10082530,10057106,10057106,10031681,10031681,10006256,10006256,9980832,9980832,9955407,9955407,9929982,9929982,9904558,9890866,9865441,9879133,9853708,9828283,9790633,9563130,9249559,5786417],[8029022,11382797,11382797,11394530,11395997,11395997,11394530,11382797,11382797,11357373,11357373,11331948,11331948,11306523,11306523,11281099,11281099,11255674,11255674,11230249,11230249,11204825,11204825,11179400,11179400,11153975,11153975,11128551,11128551,11103126,11103126,11077701,11077701,11052277,11052276,11026851,11026852,11001427,10987735,10962310,10976002,10950577,10925152,10887502,10801423,10763773,10536270,10222699,6759557],[8364535,11718310,11718310,11730043,11731510,11731510,11730043,11718310,11718310,11692886,11692886,11667461,11667461,11642037,11642037,11616612,11616612,11591187,11591187,11565763,11565763,11540338,11540338,11514913,11514913,11489489,11489489,11464064,11464064,11438639,11438639,11413215,11413215,11387790,11387790,11362365,11362365,11336941,11336940,11311516,11311516,11286091,11286090,11260666,11260666,11235241,11221549,11196124,11209816,11184391,11158966,11121316,11035237,10997587,10770084,10456513,6993371]],[[0],[52315,3408202,3340098,3418469,3419936,3417002,3340098,3406736,0],[269170,3625057,3556953,3635324,3636791,3633857,3630924,3627990,3616258,3617725,3619191,3616257,3613325,3610391,3533487,3600125,193389],[661582,4017469,3949365,4027736,4029203,4026269,4023336,4020403,4017470,4014537,4011603,4008670,4005737,4002803,3999870,3996937,3994004,3991071,3988137,3985203,3982271,3979337,3902433,3969071,562335],[1782108,5137995,5069891,5148262,5149729,5146795,5143862,5140929,5137996,5135063,5132129,5129196,5126263,5123329,5120396,5117463,5114530,5111597,5108663,5105730,5102797,5099863,5096930,5093997,5091063,5088130,5085197,5082263,5079330,5076396,4999492,5066130,1659394],[6276164,9632051,9629118,9642318,9643785,9640852,9637918,9634985,9632052,9629119,9626186,9623252,9620319,9617386,9614452,9611519,9608586,9605653,9602720,9599786,9596853,9593920,9590986,9588053,9585120,9582187,9579253,9576320,9573387,9570453,9567520,9564587,9561653,9558720,9555787,9552853,9549920,9546986,9539653,9536720,6129984],[7082160,10438047,10435114,10448314,10449781,10446848,10443914,10440981,10438048,10435115,10432182,10429248,10426315,10423382,10420448,10417515,10414582,10411649,10408716,10405782,10402849,10399916,10396982,10394049,10391116,10388183,10385250,10382316,10379383,10376450,10373516,10370583,10367650,10364717,10361783,10358850,10355917,10352983,10350050,10347117,10344183,10341250,10338317,10335383,10332450,10329516,10322183,10319250,6912514],[7427117,10783004,10780071,10793271,10794738,10791805,10788871,10785938,10783005,10780072,10777139,10774205,10771272,10768339,10765406,10762473,10759539,10756606,10753673,10750739,10747806,10744873,10741940,10739007,10736073,10733140,10730207,10727273,10724340,10721407,10718474,10715541,10712607,10709674,10706741,10703807,10700874,10697941,10695008,10692074,10689141,10686208,10683274,10680341,10677408,10674474,10671541,10668608,10665674,10662741,10659808,10656874,10653941,10651007,10643674,10640741,7234005]],11464064,10724340⟩,⟨10,16384,-48,-44,[9,19,29,49,69],[59,79,39],[[109367,909055,937928,680184,880182,909055,937928,909055,0],[0,1717563,3435126,4381874,4687315,6136144,7508985,7537858,7910268],[0,1372841,2326016,2356296,4073859,5791422,7508985,9226548,9255421],[518195,548475,454825,629149,0,608581,393533,629149,658022],[349205,340900,144292,65536,0,65536,262144,458752,489032]],[[52315,854222,883095,623884,823776,622418,883095,854222,0],[0,1120661,2283048,2966502,2908595,4010678,4338358,4249380,4090802],[0,801906,1044176,1727630,2529537,3691924,4812585,8174534,8204194],[563743,593403,391843,599180,0,593403,440701,598393,628053],[555174,531292,262144,65536,0,65536,262144,589824,619484]],[[0],[109367,909055,937928,680184,880182,909055,937928,909055,0],[109367,1826930,3544493,4491241,5290929,6245511,7618352,8418040,8446913,8819323,8848196,8590452,8790450,8819323,8848196,8819323,7910268],[109367,1826930,3544493,4917334,5870509,6817257,7618352,9335915,11053478,12771041,13717789,14517477,15472059,16844900,17644588,17673461,18045871,18074744,18103617,18016998,18045871,18074744,18103617,18074744,17165689],[627562,2345125,4062688,5435529,6388704,7335452,8136547,9854110,11571673,13289236,14235984,15035672,15990254,17363095,18162783,18193063,18564066,18594346,18623219,18675020,18703893,18732766,18683325,18712198,18703893,18732766,18761639,18712198,18703893,18732766,18761639,18732766,17823711],[976767,2694330,4411893,5784734,6737909,7684657,8485752,10203315,11920878,13638441,14585189,15384877,16339459,17712300,18511988,18542268,18913271,18943551,18972424,19024225,19053098,19081971,19073666,19061403,19053098,19083378,19133772,19164052,19192925,19221798,19172357,19201230,19192925,19221798,19250671,19201230,19192925,19221798,19250671,19221798,18312743]],[[0],[52315,854222,883095,623884,823776,622418,883095,854222,0],[52315,1172976,2335363,3137270,3820724,4062993,4864900,5192580,5221453,5132475,5162134,5073156,5221453,5192580,5103602,4945024,4090802],[52315,1172976,2335363,3137270,3939176,4622630,4864900,8226849,9347510,10509897,11311804,11995258,12237527,13039434,13367114,13396774,13425647,13336669,13366328,13395987,13425647,13396774,13307796,13149218,12294996],[616058,1736719,2899106,3701013,4502919,5186373,5428643,8790592,9911253,11073640,11875547,12559001,12801270,13603177,13930857,13960517,13990177,14019050,13995954,14024827,13990177,14019050,13995167,14024827,14053700,14019050,13994381,14024040,14053700,14024827,13935849,13777271,12923049],[1171232,2291893,3454280,4256187,5058093,5741547,5983817,9345766,10466427,11628814,12430721,13114175,13356444,14158351,14486031,14515691,14545351,14574224,14551128,14580001,14556119,14574224,14550342,14580001,14609661,14638534,14615438,14644311,14609661,14638534,14614651,14644311,14673184,14638534,14613865,14643524,14673184,14644311,14555333,14396755,13542533]],19053098,14550342⟩,⟨11,40960,-56,-56,[10,21,32,43,54,65,76],[],[[109367,7821286,8181734,8181734,8181734,8181734,8181734,7821286,0],[14621,375069,375069,84557,375069,84557,375069,375069,0],[0,259507,259507,259507,259507,238939,259507,259507,0],[822615,581155,25699,822615,622596,822615,0,675902,822615],[109367,1066678,1066678,907238,907238,907238,1066678,1066678,0],[3812666,3812666,3648260,1206159,0,1120054,3396743,3812666,3812666],[109367,804535,804535,546790,640695,546790,804535,804535,0]],[[52315,7764880,8125328,8125328,8125328,8125328,8125328,7764880,0],[57316,417764,417764,125785,417764,124319,417764,417764,0],[12314,285897,268888,273287,285897,285897,285897,285897,0],[865148,202541,37442,865148,718090,865148,0,206941,865148],[52316,850833,850833,689926,850833,688459,850833,850833,0],[3804810,3804810,3640970,1181254,0,1172620,3640970,3804810,3804810],[52315,748128,748128,488918,584288,487451,748128,748128,0]],[[0],[109367,7821286,8181734,8181734,8181734,8181734,8181734,7821286,0],[123988,7835907,8196355,8556803,8556803,8556803,8556803,8556803,8556803,8556803,8556803,8556803,8556803,8556803,8196355,7821286,0],[123988,7835907,8196355,8556803,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8816310,8556803,8196355,7821286,0],[946603,8658522,9018970,9379418,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9638925,9379418,9018970,8643901,822615],[1055970,8767889,9725200,10085648,10446096,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10705603,10446096,10085648,9710579,8643901,822615],[4868636,12580555,13537866,13898314,14258762,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14518269,14258762,13898314,13523245,12456567,4635281],[4978003,12689922,13647233,14342401,14702849,15063297,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15322804,15063297,14702849,14327780,13523245,12456567,4635281]],[[0],[52315,7764880,8125328,8125328,8125328,8125328,8125328,7764880,0],[109631,7822196,8182644,8543092,8543092,8543092,8543092,8543092,8543092,8543092,8543092,8543092,8543092,8543092,8182644,7764880,0],[121945,7834510,8194958,8555406,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8828989,8543092,8182644,7764880,0],[987093,8699658,9060106,9420554,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9694137,9408240,9047792,8630028,865148],[1039409,8751974,9550491,9910939,10271387,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10544970,10259073,9898625,9480861,8630028,865148],[4844219,12556784,13355301,13715749,14076197,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14349780,14063883,13703435,13285671,12434838,4669958],[4896534,12609099,13407616,14103429,14463877,14824325,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,15097908,14812011,14451563,14033799,13285671,12434838,4669958]],15322804,15097908⟩,⟨12,16384,-30,-32,[11,23,47],[59,71,35],[[740484,336568,422781,826481,560858,666198,171263,141910,0],[3353175,2632279,2042455,1452631,993879,666199,469591,327680,0],[3353175,2763351,2042455,1452631,993879,666199,469591,327680,0]],[[461240,674152,84328,1019305,688632,993662,0,469374,272766],[3407872,2818048,2097152,1507328,917504,720896,393216,196608,0],[3407872,3080192,2359296,1769472,1179648,720896,393216,196608,0]],[[0],[740484,336568,422781,826481,560858,666198,171263,141910,0],[4093659,3689743,3775956,4179656,3914033,4019373,3524438,3495085,3353175,2632279,2042455,1452631,993879,666199,469591,327680,0],[7446834,7042918,7129131,7532831,7267208,7372548,6877613,6848260,6706350,6116526,5395630,4805806,4347054,4019374,3822766,3680855,3353175,2763351,2042455,1452631,993879,797271,655360,327680,0]],[[0],[461240,674152,84328,1019305,688632,993662,0,469374,272766],[3869112,4082024,3492200,4427177,4096504,4401534,3811710,3877246,3680638,3090814,2369918,1780094,1190270,993662,665982,469374,272766],[7276984,7489896,7162216,7835049,7507369,7809406,7481726,7285118,7088510,6760830,6171006,5450110,4860286,4401534,4073854,3877246,3680638,3352958,2632062,2042238,1452414,993662,665982,469374,272766]],3757230,3811710⟩,⟨13,49152,-48,-48,[12,25,38,51,64,77],[],[[109367,7591910,7821286,7722982,7722982,7722982,7821286,7591910,0],[14620,109230,109230,10926,109230,10926,109230,109230,0],[1604858,1703162,1406781,1225671,0,1205103,1286335,1703162,1593931],[462167,367420,25699,462167,235361,462167,0,462167,462167],[109367,699191,699191,441447,502583,441447,699191,699191,0],[4451238,4451238,3468198,1160135,0,1074031,3468198,4451238,4451238]],[[52315,7535504,7764880,7666576,7666576,7666576,7764880,7535504,0],[263738,319324,319324,0,319324,221020,319324,319324,319324],[1604213,1760753,1447363,1237419,0,1250028,1422530,1760753,1662449],[1045164,12610,577906,1045164,822894,1045164,540464,0,1045164],[52315,715360,715360,456150,446177,454683,715360,715360,0],[4466134,4466134,3483094,1138810,0,1113167,3483094,4466134,4466134]],[[0],[109367,7591910,7821286,7722982,7722982,7722982,7821286,7591910,0],[123987,7606530,7835906,7930516,7930516,7832212,7930516,7930516,7930516,7930516,7930516,7832212,7930516,7930516,7821286,7591910,0],[1728845,9211388,9440764,9539068,9633678,9633678,9535374,9633678,9633678,9633678,9633678,9633678,9535374,9633678,9633678,9633678,9633678,9633678,9535374,9633678,9633678,9524448,9415217,9185841,1593931],[2191012,9673555,9902931,10001235,10095845,10095845,10001235,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,10095845,9986615,9877384,9648008,2056098],[2300379,9782922,10372746,10602122,10700426,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10795036,10685806,10576575,10347199,9648008,2056098],[6751617,14234160,14823984,15053360,15151664,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15246274,15137044,15027813,14798437,14099246,6507336]],[[0],[52315,7535504,7764880,7666576,7666576,7666576,7764880,7535504,0],[316053,7799242,8028618,8084204,8084204,7985900,8084204,8084204,8084204,8084204,8084204,7985900,8084204,8084204,8084204,7854828,319324],[1920266,9403455,9632831,9789371,9844957,9844957,9746653,9844957,9844957,9844957,9844957,9844957,9746653,9844957,9844957,9844957,9844957,9844957,9746653,9844957,9844957,9844957,9746653,9517277,1981773],[2965430,10448619,10677995,10834535,10890121,10890121,10834535,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10890121,10791817,10562441,3026937],[3017745,10500934,11163979,11393355,11549895,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11605481,11507177,11277801,10562441,3026937],[7483879,14967068,15630113,15859489,16016029,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,16071615,15973311,15743935,15028575,7493071]],15246274,16071615⟩,⟨14,24576,-40,-40,[13,27,41,55,69],[],[[109367,870070,870070,612326,681188,612326,870070,870070,0],[358979,0,358979,101235,101235,80667,455412,386549,386549],[4279774,4348637,3716810,1434933,0,1340012,3846077,4376206,4376206],[98304,98304,167166,68862,0,0,98304,125874,194736],[8020074,8020074,5576633,1808182,0,1808182,5358903,8047644,8047644]],[[52315,723087,723087,463876,624783,462409,723087,723087,0],[479491,479491,479491,442049,0,381187,381187,381187,479491],[4273001,4273001,3958772,1357110,0,1361575,3927350,4174697,4174697],[259990,161686,161686,63382,0,63382,126764,126764,63382],[7795804,7859186,5487502,1825992,0,1825992,5450060,7760882,7760882]],[[0],[109367,870070,870070,612326,681188,612326,870070,870070,0],[468346,1229049,1229049,1229049,1229049,971305,1229049,1325482,1325482,1256619,1256619,1067738,1325482,1325482,1256619,1256619,386549],[4748120,5508823,5577686,5577686,5577686,5577686,5508823,5605256,5674119,5674119,5605256,5605256,5605256,5674119,5701688,5701688,5701688,5632825,5632825,5701688,5701688,5701688,5632825,5632825,4762755],[4846424,5607127,5675990,5675990,5744852,5744852,5744852,5744852,5772423,5772423,5841285,5841285,5772422,5772423,5799992,5841285,5868855,5868855,5868854,5799992,5799993,5868855,5896424,5896424,5896424,5827561,5827562,5896424,5896424,5896424,5827561,5827561,4957491],[12866498,13627201,13696064,13696064,13764926,13764926,13764926,13764926,13792497,13792497,13861359,13861359,13861359,13792497,13820066,13861359,13888929,13888929,13888929,13888929,13820067,13888929,13916498,13916499,13916499,13916499,13916498,13916498,13916499,13944068,13944068,13944068,13944068,13875206,13944068,13944068,13944068,13944068,13875205,13875205,13005135]],[[0],[52315,723087,723087,463876,624783,462409,723087,723087,0],[531806,1202578,1202578,1202578,1202578,1165136,1202578,1202578,1202578,1202578,1202578,1104274,1104274,1104274,1202578,1202578,479491],[4804807,5475579,5475579,5475579,5475579,5475579,5475579,5475579,5475579,5475579,5475579,5475579,5377275,5377275,5475579,5475579,5475579,5377275,5377275,5278971,5278971,5377275,5377275,5377275,4654188],[5064797,5735569,5735569,5735569,5735569,5735569,5735569,5735569,5735569,5735569,5735569,5735569,5637265,5637265,5735569,5735569,5735569,5637265,5637265,5538961,5602343,5637265,5637265,5637265,5538961,5538961,5440657,5504039,5504039,5504039,5504039,5440657,4717570],[12860601,13531373,13594755,13594755,13594755,13594755,13594755,13594755,13594755,13594755,13594755,13594755,13594755,13496451,13531373,13594755,13594755,13594755,13496451,13496451,13398147,13496451,13496451,13496451,13496451,13398147,13398147,13363225,13398147,13398147,13398147,13398147,13299843,13299843,13264921,13264921,13264921,13264921,13264921,13201539,12478452]],13820067,13398147⟩,⟨15,32768,-40,-40,[14,29,44,74],[59],[[240439,109367,15531,109367,170844,39772,15531,0,131072],[0,0,0,0,0,0,18741300,20094254,19963182],[240439,224909,200668,69596,131072,0,131072,0,91301],[1345304,841562,1275709,439239,0,499345,1235937,1104865,973793]],[[179283,112904,128435,4400,110332,0,128435,112904,126967],[0,0,0,0,0,0,112905,243977,133644],[179283,68950,161180,50847,66378,0,131072,112904,243976],[978375,868042,960272,557381,0,545027,930164,911996,1043068]],[[0],[240439,109367,15531,109367,170844,39772,15531,0,131072],[240439,240439,240439,240439,240439,240439,18981739,20334693,20203621,20109785,20203621,20265098,20134026,20109785,20094254,20225326,20094254],[480878,480878,480878,480878,480878,480878,19222178,20575132,20559602,20535361,20444060,20505537,20490007,20465766,20334694,20465765,20450235,20425994,20294922,20356399,20225327,20356398,20225326,20316627,20185555],[1826182,1826182,1826182,1826182,1826182,1826182,20567482,21920436,21904906,21880665,21835311,21850841,21835311,21811070,21795539,21811069,21795539,21771298,21725944,21701703,21570631,21701702,21686172,21661931,21530859,21592336,21461264,21592335,21461263,21552564,21421492,21290420,21159348]],[[0],[179283,112904,128435,4400,110332,0,128435,112904,126967],[179283,179283,179283,179283,179283,179283,292188,423260,356881,372412,262079,354309,243977,372412,356881,370944,260611],[358566,358566,358566,358566,358566,358566,471471,602543,536164,584440,518061,533592,423260,554332,536164,667236,600857,616388,506055,598285,487953,616388,600857,614920,504587],[1336941,1336941,1336941,1336941,1336941,1336941,1449846,1580918,1514539,1562815,1496436,1544712,1478333,1532707,1514539,1645611,1579232,1627508,1561129,1576660,1466328,1597400,1579232,1710304,1643925,1659456,1549123,1641353,1531021,1659456,1643925,1657988,1547655]],21570631,1466328⟩,⟨16,32768,-40,-24,[15,31,47,63],[79],[[515268,378930,247858,240217,192098,81028,82563,0,75312],[515268,384196,273126,323170,192098,267410,131072,0,75311],[524288,387950,0,75311,201117,90048,140091,9019,84331],[515269,384197,434240,323170,192098,267410,131072,0,75312]],[[417271,274172,143100,99170,143100,137086,26158,0,131072],[417270,286198,280184,274171,143099,274171,131072,0,131072],[417270,274171,143099,274171,143099,137086,131072,0,131072],[417270,286198,280185,274171,143099,274171,131072,0,131072]],[[0],[515268,378930,247858,240217,192098,81028,82563,0,75312],[1030536,899464,788394,838438,707366,782678,646340,515268,590580,459508,348438,398482,267410,342722,206384,75312,150623],[1554824,1423752,1312682,1362726,1231654,1306966,1170628,1039556,1114868,983796,872726,922770,791698,867010,730672,599600,674911,543839,432770,482813,351741,427053,290715,159643,234954],[2070093,1939021,1989064,1877995,1746923,1822235,1691163,1741206,1630137,1499065,1574376,1438039,1306967,1382279,1251207,1301250,1190180,1059108,1134420,998082,867010,942322,811250,861293,750223,619151,694463,558125,427053,502365,366027,234955,310266]],[[0],[417271,274172,143100,99170,143100,137086,26158,0,131072],[834541,703469,697455,691442,560370,691442,548343,417271,548343,417271,411257,405243,274172,405243,262144,131072,262144],[1251811,1120739,1114725,1108712,977640,1108712,965613,834541,965613,834541,828528,822514,691442,822514,679415,548343,679415,548343,542329,536315,405244,536315,393216,262144,393216],[1669081,1538009,1531996,1525982,1394910,1525982,1394910,1388897,1382883,1251811,1382883,1239784,1108713,1239784,1108712,1102699,1096685,965613,1096685,953586,822514,953586,822514,816500,810487,679415,810486,667387,536316,667387,524288,393216,524288]],867010,1108713⟩,⟨17,65536,-32,-32,[16,33,50,67],[],[[109367,8509414,9261611,9261611,9241043,9261611,9261611,8509414,0],[109367,495842,472341,475274,495842,495842,495842,495842,0],[109367,2316262,1754295,2316262,2153889,2316262,1754295,2316262,0],[635962,408759,373818,635962,635962,635962,0,408759,635962]],[[52316,8453009,9186104,9186104,9184638,9186104,9186104,8453009,0],[52315,470871,470871,469404,469404,470871,469404,469404,0],[52315,2261323,2233467,2259856,2097483,2258390,2233467,2259856,0],[265077,262144,1466,263610,235754,262144,0,260677,235754]],[[0],[109367,8509414,9261611,9261611,9241043,9261611,9261611,8509414,0],[218734,8618781,9370978,9757453,9757453,9736885,9757453,9757453,9757453,9757453,9757453,9757453,9757453,9757453,9261611,8509414,0],[328101,8728148,10935043,11687240,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,12073715,11577873,10825676,8509414,0],[964063,9364110,11571005,12323202,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12709677,12213835,11461638,9145376,635962]],[[0],[52316,8453009,9186104,9186104,9184638,9186104,9186104,8453009,0],[104631,8505324,9238419,9656975,9656975,9656975,9656975,9656975,9656975,9655509,9656975,9656975,9655508,9655508,9186104,8453009,0],[156946,8557639,10766647,11499742,11918298,11918298,11918298,11918298,11918298,11918298,11916832,11918298,11918298,11916831,11916831,11916831,11915365,11916831,11916831,11915364,11915364,11445960,10712865,8453009,0],[422023,8822716,11031724,11764819,12183375,12183375,12183375,12183375,12183375,12183375,12181909,12183375,12183375,12181908,12181908,12181908,12180442,12181908,12181908,12180441,12180441,12180441,12178975,12178975,12177508,12177508,12176041,12176041,12151118,11681714,10948619,8688763,235754]],12709677,12180442⟩,⟨18,24576,-14,-16,[17,53],[71,35],[[178420,276724,571636,589824,294912,196608,98304,0,98304],[589824,491520,393216,98304,0,18188,116492,411404,509708]],[[344893,292496,531407,557115,0,557115,458811,360507,324613],[232502,196608,98304,0,98304,0,25708,124012,212222]],[[0],[178420,276724,571636,589824,294912,196608,98304,0,98304],[768244,866548,1161460,1179648,1081344,983040,688128,589824,688128,983040,1081344,1099532,804620,706316,608012,509708,608012]],[[0],[344893,292496,531407,557115,0,557115,458811,360507,324613],[577395,541501,763909,789617,753723,789617,753723,655419,557115,655419,743629,769337,681127,769337,671033,572729,536835]],589824,557115⟩,⟨19,73728,-32,-32,[18,37,56,75],[],[[109367,7591910,7918123,7830453,7854715,7830453,7918123,7591910,0],[107729,83467,107729,20059,105617,0,107729,83467,49230],[109367,1398758,1166449,1398758,1105313,1398758,1166449,1398758,0],[120445,96183,120445,93250,112762,96183,0,96183,120445]],[[52315,7535504,7799776,7701472,7798309,7701472,7799776,7535504,0],[50849,23654,49382,25120,50849,23654,49382,25120,0],[52315,1343819,1110043,1342352,1048907,1340886,1110043,1342352,0],[43308,19046,41841,17579,36271,13179,0,3503,43308]],[[0],[109367,7591910,7918123,7830453,7854715,7830453,7918123,7591910,0],[217096,7699639,8025852,8001590,8025852,7938182,8025852,8001590,8025852,8001590,8023740,7938182,8025852,8001590,7967353,7641140,49230],[326463,7809006,9098397,9424610,9400348,9424610,9400348,9424610,9400348,9424610,9400348,9424610,9400348,9424610,9400348,9424610,9400348,9424610,9400348,9424610,9400348,9366111,9039898,7641140,49230],[446908,7929451,9218842,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9545055,9520793,9486556,9160343,7761585,169675]],[[0],[52315,7535504,7799776,7701472,7798309,7701472,7799776,7535504,0],[103164,7586353,7850625,7823430,7849158,7824896,7850625,7823430,7849158,7824896,7850625,7823430,7849158,7824896,7799776,7535504,0],[155479,7638668,8930172,9194444,9167249,9192977,9168715,9194444,9167249,9192977,9168715,9194444,9167249,9192977,9168715,9191511,9167248,9192977,9165782,9191510,9167248,9142128,8877856,7535504,0],[198787,7681976,8973480,9237752,9213490,9236285,9212023,9237752,9213490,9236285,9212023,9237752,9213490,9236285,9212023,9237752,9210557,9236285,9212023,9237752,9210557,9236285,9212023,9234819,9210556,9236285,9209090,9234818,9210556,9185436,8921164,7578812,43308]],9520793,9210557⟩,⟨20,32768,-16,-12,[19],[59,79,39],[[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[4718592,3276800,2097152,1179648,524288,131072,0,131072,524288]],[[0],[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[0],[4718592,3276800,2097152,1179648,524288,131072,0,131072,524288]],0,0⟩,⟨21,49152,-24,-24,[20,41,62],[],[[1121870,892271,314879,43560,269457,0,314879,852500,1012502],[1012415,782817,586209,0,78191,8817,205425,743046,821236],[934224,622814,426206,196608,0,160002,356610,894231,743045]],[[994868,826058,288438,4400,143101,0,288438,826058,942552],[903567,851767,314146,30108,51801,0,261240,829560,968261],[851766,903038,365417,168809,0,138700,335308,903628,916460]],[[0],[1121870,892271,314879,43560,269457,0,314879,852500,1012502],[2134285,1904687,1708079,1478480,1281872,1130687,1327295,1864916,2024917,1795319,1598711,1012503,1090693,1057925,1595546,1755548,1833738],[3068509,2838911,2642303,2412704,2216096,2294287,2490895,3028516,2959141,2729543,2532935,2221525,2024918,2221526,2759147,2919148,2767962,2538364,2341756,2030346,1952156,2489777,2649779,2727969,2576783]],[[0],[994868,826058,288438,4400,143101,0,288438,826058,942552],[1898435,1846635,1677825,1140205,1046669,994868,1256108,1824428,1963129,1794319,1256699,972661,1111362,1117998,1655618,1794319,1910813],[2750201,2801473,2749673,2580863,2043243,2037135,2233743,2802063,2814895,2866167,2697357,2159737,1963129,2159736,2728056,2866757,2879589,2813851,2276230,2079622,2027822,2559246,2697947,2814441,2827273]],2024918,1963129⟩,⟨22,40960,-24,-24,[21,43,65],[],[[582734,615434,291287,127447,0,127447,291287,615434,487988],[615434,582734,258587,94747,127447,0,163840,487988,615434],[1106954,979507,655360,163840,0,163840,655360,979507,1012207]],[[582088,593398,269251,105411,0,105411,269251,593398,587088],[597798,492387,168240,4400,6310,0,163840,487987,494297],[1022000,1015690,655360,163840,0,163840,588041,912189,1017600]],[[0],[582734,615434,291287,127447,0,127447,291287,615434,487988],[1198168,1230868,1198168,874021,710181,742881,906721,1230868,1198168,1230868,906721,742881,615435,779275,1103422,1230868,1103422],[2305122,2337822,2305122,2177675,1853528,1849835,2013675,2337822,2305122,2337822,2210375,1886228,1722389,1886229,2210376,2337822,2210376,2243075,1918928,1755088,1758782,2082929,2210375,2243075,2115629]],[[0],[582088,593398,269251,105411,0,105411,269251,593398,587088],[1179886,1191196,1085785,761638,597798,703209,867049,1191196,1184886,1087695,763548,599708,593398,757238,1081385,1087695,1081385],[2201886,2213196,2206886,2101475,1777328,1725209,1889049,2213196,2206886,2208796,2103385,1779238,1615398,1779238,2103385,2208796,2202486,2105295,1781148,1617308,1669427,1993574,2098985,2105295,2098985]],1722389,1615398⟩,⟨23,90112,-24,-24,[22,45,68],[],[[109367,8280038,8760636,8813782,8584406,8813782,8760636,8280038,0],[109367,3692518,3551990,3605137,3639372,3605137,3551990,3692518,0],[109367,2086886,1726438,1999505,1804364,1999505,1726438,2086886,0]],[[52316,8223633,8616849,8671462,8528001,8669995,8616849,8223633,0],[52315,3637579,3494118,3548731,3582966,3547264,3494118,3636112,0],[52316,2031947,1671499,1943099,1747958,1941633,1670033,2030481,0]],[[0],[109367,8280038,8760636,8813782,8584406,8813782,8760636,8280038,0],[218734,8389405,11972556,12453154,12506300,12365773,12506300,12453154,12418919,12453154,12506300,12365773,12506300,12453154,11972556,8280038,0],[328101,8498772,12081923,14059442,14540040,14593186,14452659,14593186,14540040,14505805,14540040,14593186,14452659,14593186,14540040,14505805,14540040,14593186,14452659,14593186,14540040,14059442,11972556,8280038,0]],[[0],[52316,8223633,8616849,8671462,8528001,8669995,8616849,8223633,0],[104631,8275948,11861212,12254428,12309041,12165580,12307574,12254428,12218726,12252961,12307574,12164113,12306107,12252961,11859745,8223633,0],[156947,8328264,11913528,13893159,14286375,14340988,14197527,14339521,14286375,14250674,14284909,14339522,14196061,14338055,14284909,14249207,14283442,14338055,14194594,14336588,14283442,13890226,11859745,8223633,0]],14452659,14196061⟩,⟨24,32768,-8,-8,[23,47],[71],[[0,917504,1310720,1179648,1310720,1703936,2203640,2859000,3776504],[0,499704,368632,499704,892920,1286136,1941496,2859000,3776504]],[[0,864926,995998,864926,995998,1389214,1991654,2647014,3564518],[0,602440,471368,602440,733512,1126728,1782088,2647014,3564518]],[[0],[0,917504,1310720,1179648,1310720,1703936,2203640,2859000,3776504],[0,917504,1417208,1810424,1679352,1810424,2203640,2859000,3776504,4694008,5087224,4956152,5087224,5480440,5980144,6635504,7553008]],[[0],[0,864926,995998,864926,995998,1389214,1991654,2647014,3564518],[0,864926,1467366,1598438,1467366,1598438,1991654,2647014,3564518,4429444,4560516,4429444,4560516,4953732,5556172,6211532,7129036]],1679352,1467366⟩,⟨25,81920,-24,-24,[24,49,74],[],[[109367,1687288,1359608,1582285,1321608,1582285,1300454,1628134,0],[408354,126523,327680,0,222678,0,268527,45849,268527],[655360,432683,655360,327680,0,247006,574686,292855,553532]],[[52315,1573194,1266668,1525879,1265201,1524412,1263735,1571728,0],[329993,69315,328526,10266,190511,0,237827,47315,236360],[657672,467161,647406,319726,0,327680,635673,374995,634206]],[[0],[109367,1687288,1359608,1582285,1321608,1582285,1300454,1628134,0],[517721,2095642,1813811,2014968,1729962,1990639,1708808,2036488,1754657,1955815,1628135,1850812,1628134,1896661,1673983,1896661,268527],[1173081,2751002,2528325,2751002,2469171,2670328,2423322,2691848,2469171,2691848,2410017,2611175,2283495,2611174,2329344,2590020,2329344,2552021,2224341,2471347,2248669,2471347,2227515,2450193,822059]],[[0],[52315,1573194,1266668,1525879,1265201,1524412,1263735,1571728,0],[382308,1903187,1642509,1901720,1595194,1854405,1593728,1901721,1641043,1900254,1581994,1762239,1571728,1809555,1619043,1808088,236360],[1039980,2560859,2370348,2559392,2368881,2549126,2321566,2559393,2368882,2557926,2367415,2547660,2229401,2537394,2276716,2535927,2275249,2534460,2216200,2445228,2254716,2443761,2253249,2442294,870566]],2283495,2229401⟩,⟨26,49152,-24,-24,[25,51,77],[],[[1231829,1160243,570419,43561,302225,0,570419,1160243,1137082],[858018,881179,291355,94747,23161,0,196608,786432,858018],[1447842,1376256,786432,196608,0,196608,505114,1376256,1353095]],[[1065802,1011852,422028,225420,175869,0,422028,1011852,957901],[889933,840382,250558,53950,0,49550,246158,835982,786432],[1326705,1376256,786432,196608,0,196608,682930,1272754,1322305]],[[0],[1231829,1160243,570419,43561,302225,0,570419,1160243,1137082],[2089847,2113008,2041422,1451598,1254990,1231829,1428437,2018261,2089847,2018261,1428437,1231829,1160243,1356851,1946675,2018261,1995100],[3537689,3560850,3489264,3417678,2827854,2679671,2876279,3466103,3537689,3466103,3394517,2804693,2608085,2804693,3394517,3466103,3442942,3371356,2781532,2584924,2733107,3322931,3394517,3371356,3348195]],[[0],[1065802,1011852,422028,225420,175869,0,422028,1011852,957901],[1955735,1906184,1852234,1262410,1065802,1115352,1311961,1901785,1852234,1798284,1208460,1011852,1061402,1258010,1847834,1798284,1744333],[3282440,3331991,3282440,3228490,2638666,2442058,2638666,3228490,3278041,3228490,3174540,2584716,2388108,2584715,3174539,3224090,3174540,3120589,2530765,2334157,2530764,3120588,3170139,3120589,3066638]],2608085,2388108⟩,⟨27,73728,-24,-24,[26,53,80],[],[[452731,307003,313048,18136,145728,0,294912,412207,539799],[307003,434595,139683,145728,0,127593,244887,539799,394071],[452731,307002,108552,18135,145728,0,294912,412206,539799]],[[483540,346940,294912,0,138067,1467,296379,316625,454691],[345473,483540,188628,136600,0,138066,158312,453224,316624],[483540,299025,294912,0,138067,1467,296379,316625,454691]],[[0],[452731,307003,313048,18136,145728,0,294912,412207,539799],[759734,887326,741598,747643,452731,580324,697618,992530,846802,974394,707119,685527,539800,834711,952006,1079598,933870],[1212465,1340057,1194329,1200374,1054645,1033055,1150349,1445261,1299533,1427125,1281397,1287442,992531,1287442,1404737,1532329,1386601,1514193,1246918,1225326,1246918,1374510,1491805,1619397,1473669]],[[0],[483540,346940,294912,0,138067,1467,296379,316625,454691],[829013,967080,830480,778452,483540,621607,641852,936764,800165,938231,643319,591291,454691,749603,769849,907915,771315],[1312553,1450620,1314020,1261992,1125392,1105147,1125392,1420304,1283705,1421771,1285171,1233143,938232,1233143,1253389,1391455,1254856,1392922,1098010,1045982,1066228,1204294,1224540,1362606,1226006]],992531,938232⟩,⟨28,49152,-16,-16,[27,55],[],[[505910,583157,779765,758095,286088,758095,562887,196608,0],[779765,413486,216878,21670,218278,21670,0,196608,273855]],[[0,156540,315082,511690,371544,568152,371544,237835,41227],[526925,330317,196608,0,196608,56462,253070,411612,568152]],[[0],[505910,583157,779765,758095,286088,758095,562887,196608,0],[1285675,1362922,1559530,1537860,1171581,1537860,1342652,976373,779765,976373,1053620,1031950,954703,1031950,836742,470463,273855]],[[0],[0,156540,315082,511690,371544,568152,371544,237835,41227],[526925,683465,842007,1038615,898469,1095077,898469,764760,568152,764760,923302,1079842,979764,1136304,939696,805987,609379]],779765,568152⟩,⟨29,114688,-16,-16,[28,57],[],[[10639334,10180582,10639334,11098086,11032550,11098086,10639334,10180582,0],[0,4730031,4271279,3812527,3878063,3812527,4271279,4730031,4271279]],[[52315,10124176,10582928,11041680,10976144,11041680,10582928,10124176,0],[52315,4782992,4324240,3865488,3931024,3865488,4324240,4782992,0]],[[0],[10639334,10180582,10639334,11098086,11032550,11098086,10639334,10180582,0],[10639334,15369365,14910613,15369365,15828117,15762581,15828117,15369365,14910613,15369365,15828117,15762581,15828117,15369365,14910613,14451861,4271279]],[[0],[52315,10124176,10582928,11041680,10976144,11041680,10582928,10124176,0],[104630,10176491,14907168,15365920,15824672,15759136,15824672,15365920,14907168,15365920,15824672,15759136,15824672,15365920,14907168,10124176,0]],14910613,14907168⟩,⟨30,32768,-16,-16,[29],[59],[[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[0],[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[0],[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],0,0⟩,⟨31,122880,-16,-16,[30,61],[],[[9852902,8968166,9852902,10344422,10213350,10344422,9852902,9361382,0],[0,4271279,3779759,3288239,3419311,3288239,3779759,4271279,3779759]],[[52315,9304976,9796496,10288016,10156944,10288016,9796496,9304976,0],[52315,4324240,3832720,3341200,3472272,3341200,3832720,4324240,0]],[[0],[9852902,8968166,9852902,10344422,10213350,10344422,9852902,9361382,0],[9852902,14124181,13632661,14124181,14615701,14484629,14615701,14124181,13632661,14124181,14615701,14484629,14615701,14124181,13632661,13141141,3779759]],[[0],[52315,9304976,9796496,10288016,10156944,10288016,9796496,9304976,0],[104630,9357291,13629216,14120736,14612256,14481184,14612256,14120736,13629216,14120736,14612256,14481184,14612256,14120736,13629216,9304976,0]],13632661,13629216⟩,⟨32,65536,-16,-16,[31,63],[],[[0,172757,434901,410998,590517,363543,452329,309011,109367],[481150,281506,138188,226974,0,179519,155616,417760,590517]],[[0,110994,373138,375518,516266,312647,363468,204771,22992],[493274,311495,152798,203619,0,140748,143128,405272,516266]],[[0],[0,172757,434901,410998,590517,363543,452329,309011,109367],[481150,653907,916051,892148,1071667,872023,933479,817491,590517,852661,1025418,1008277,1181034,954060,1042846,899528,699884]],[[0],[0,110994,373138,375518,516266,312647,363468,204771,22992],[493274,604268,866412,868792,1009540,827761,856742,719885,516266,778410,889404,921538,1032532,828913,879734,721037,539258]],590517,516266⟩,⟨33,81920,-16,-16,[32,65],[],[[0,327680,655360,1638400,1756217,1638400,655360,327680,0],[1756217,1428537,445497,117817,0,117817,445497,1428537,1756217]],[[17009,344689,672369,1655409,1759796,1638400,655360,327680,0],[1759796,1432116,449076,121396,0,104387,432067,1415107,1742787]],[[0],[0,327680,655360,1638400,1756217,1638400,655360,327680,0],[1756217,2083897,2411577,3394617,3512434,3394617,3066937,2083897,1756217,2083897,3066937,3394617,3512434,3394617,2411577,2083897,1756217]],[[0],[17009,344689,672369,1655409,1759796,1638400,655360,327680,0],[1776805,2104485,2432165,3415205,3519592,3398196,3070516,2087476,1759796,2087476,3070516,3398196,3502583,3381187,2398147,2070467,1742787]],1756217,1759796⟩,⟨34,65536,-16,-16,[33,67],[],[[0,262144,524288,262144,320367,241576,503720,262144,0],[524288,262144,20568,282712,203921,262144,0,262144,524288]],[[0,262144,503720,241576,290398,238642,500786,262144,0],[672369,410225,171583,433727,381971,430793,0,410225,672369]],[[0],[0,262144,524288,262144,320367,241576,503720,262144,0],[524288,786432,1048576,786432,844655,807000,1028008,786432,524288,786432,1048576,786432,844655,765864,1028008,786432,524288]],[[0],[0,262144,503720,241576,290398,238642,500786,262144,0],[672369,934513,1176089,913945,962767,937447,1173155,934513,672369,934513,1176089,931579,962767,911011,1173155,934513,672369]],524288,672369⟩,⟨35,98304,-16,-16,[34,69],[],[[0,393216,786432,1266513,1154954,1245944,402373,393216,0],[1266513,873297,413785,20569,111559,0,393216,873297,1266513]],[[17009,410225,522819,1284988,1172608,1280589,786432,393216,0],[1284988,891772,397615,4399,112380,0,393216,874763,1267979]],[[0],[0,393216,786432,1266513,1154954,1245944,402373,393216,0],[1266513,1659729,2052945,2533026,2421467,2512457,2119241,1659729,1266513,1659729,2139810,2533026,2421467,2512457,1668886,1659729,1266513]],[[0],[17009,410225,522819,1284988,1172608,1280589,786432,393216,0],[1301997,1695213,1807807,2569976,2457596,2565577,2172361,1678204,1284988,1678204,2159751,2552967,2440587,2548568,2054411,1661195,1267979]],1266513,1284988⟩,⟨36,49152,2,0,[],[71,35],[],[],[[0]],[[0]],-196608,0⟩,⟨37,147456,-16,-16,[36,73],[],[[8181734,7591910,8181734,8378342,8443878,8378342,8181734,7591910,0],[1441792,851968,262144,65536,0,65536,262144,851968,262144]],[[52315,7535504,8125328,8324869,8387472,8027024,8125328,7535504,0],[52315,2947984,2358160,2456464,2096016,2158619,2358160,2947984,0]],[[0],[8181734,7591910,8181734,8378342,8443878,8378342,8181734,7591910,0],[9623526,9033702,9623526,9820134,9885670,9820134,9623526,9033702,8443878,9033702,9230310,9295846,9230310,9033702,8443878,7854054,262144]],[[0],[52315,7535504,8125328,8324869,8387472,8027024,8125328,7535504,0],[104630,7587819,10483488,11073312,11272853,11335456,10975008,11073312,10483488,11073312,11272853,11335456,10975008,11073312,10483488,7535504,0]],8443878,10483488⟩,⟨38,73728,-16,-16,[37,75],[],[[0,294912,589824,318414,589824,294912,589824,294912,0],[589824,294912,0,294912,0,271410,0,294912,589824]],[[1467,296379,589824,294912,589824,294912,589824,294912,0],[589824,294912,0,294912,0,294912,0,293445,588357]],[[0],[0,294912,589824,318414,589824,294912,589824,294912,0],[589824,884736,1179648,908238,1179648,884736,1179648,884736,589824,884736,1179648,908238,1179648,884736,1179648,884736,589824]],[[0],[1467,296379,589824,294912,589824,294912,589824,294912,0],[591291,886203,1179648,884736,1179648,884736,1179648,884736,589824,884736,1178181,884736,1178181,883269,1178181,883269,588357]],589824,589824⟩,⟨39,98304,-16,-16,[38,77],[],[[0,393216,786432,1966080,3145728,1966080,786432,393216,0],[3145728,2752512,1572864,393216,0,393216,1572864,2752512,3145728]],[[17009,410225,803441,1983089,3162737,1966080,786432,393216,0],[3162737,2769521,1524456,393216,0,393216,1572864,2752512,3145728]],[[0],[0,393216,786432,1966080,3145728,1966080,786432,393216,0],[3145728,3538944,3932160,5111808,6291456,5898240,4718592,3538944,3145728,3538944,4718592,5898240,6291456,5111808,3932160,3538944,3145728]],[[0],[17009,410225,803441,1983089,3162737,1966080,786432,393216,0],[3179746,3572962,3966178,5145826,6325474,5932258,4735601,3555953,3162737,3555953,4735601,5915249,6308465,5111808,3932160,3538944,3145728]],3145728,3162737⟩,⟨40,65536,0,4,[],[79,39],[],[],[[0]],[[0]],0,(-1048576)⟩]
set_option maxRecDepth 200000 in
private def c40b9_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[(3,1),(13,0)],[(14,0)],[(4,1),(15,0)],[(16,0)],[(0,3),(1,2),(5,1),(17,0)],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[(0,4),(3,2),(8,1),(23,0)],[(24,0)],[(1,3),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[],[(30,0)],[(12,1),(31,0)],[(6,2),(32,0)],[],[],[(0,5),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,3),(8,2)],[(16,1)],[],[(0,6),(1,4),(5,2),(9,2),(17,1)],[],[(3,3),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,7),(2,4),(11,1),(20,1)],[(4,4)],[(1,5),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,5),(14,2)],[(1,6),(9,3),(25,1)],[(6,4)],[(0,8),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,4),(7,4),(28,1)],[],[],[],[(30,1)],[(8,3),(18,2)],[(12,3),(31,1)],[(4,6)],[(0,9),(6,5),(19,2),(32,1)],[],[],[(2,6),(20,2)]]
private def c40b9_domMs : List Nat := [290209229724188672,288235049080324096,722968486818611200,1224979098662600704,722968486818611200,20480,722968486818611200,75632880281888081639440,76075602139657110839312,76556329795379259820048,75707385652683918549008,567869190311103504121924,75707385652683918549008,76556334369347631368208,265082054228673428979728,265082054263892160841744,75706160673585255948304,114540463689332836074564,75707383260137489702928,567887637055142853869636,265082054263892160806928,76556334369347631368208,75706160678258180366352,613921495880760962711806,76074377160558448214032,265082054263892160841744,189524190537977837422608,567887646044818776589380,75558874947111127875584,909060159638425131024384,75560099926209790484480,190098309400883009487996,190723192856379887029304,76556334369347631368208,190098309400848582640700,512,75707239144949411749888,189524190537977837422608,190098327415247159493716,18889465931478580854784,290209229724188672,613916884194742468215038,290209229724188672,188920068676694417867900,567887646044818776589380,76075602139657110839312,290209229724188672,7097384817613043007742,722968486818611200,152319377537925847778420,76075602139657110839312,190098318425605596578940,290209229724188672,616282661107797275574526,76556334369347631368208,802816155195546771259476,76703908330870839765008,148798958282776518672,290209229724188672,1,290209229724188672,517738413742787420176,265656191141161482912836,190098309400883009487996,76556334369347631368208,613916884194742468215038,290209229724188672,189505743776312041964600,76074377160558448238608,621005027590666920788222,290209229724188672,1208925819614629174706176,290209229724188672,443951437447949213696,264457152776370362056772,190098309400848649749628,76556334369347631368208,613916884194742467952830,290209229724188672,256,189524190537977837422608]
set_option maxRecDepth 200000 in
private def c40b9_domL : List (List Nat) := [[22,30,31,32,38,39,40,41,42,48,49,50,58],[22,38,42,58],[21,23,29,33,47,51,57,59],[20,24,56,60],[21,23,29,33,47,51,57,59],[12,14],[21,23,29,33,47,51,57,59],[4,11,12,13,14,15,20,24,28,34,36,37,43,44,46,52,56,60,66,76],[4,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[4,11,14,15,19,25,28,34,36,44,55,61,65,66,68,69,76],[4,13,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,76],[2,6,16,26,35,44,45,53,62,70,75,76,77,78],[4,13,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,76],[4,11,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[4,19,25,36,44,55,61,65,69,75,76,77],[4,11,15,19,25,35,36,44,45,55,61,65,69,75,76,77],[4,13,21,23,29,33,36,37,43,44,47,51,57,59,67,76],[2,6,10,16,18,26,27,36,45,54,62,64,70,75,76],[4,13,20,21,23,24,36,37,43,44,56,57,59,60,67,76],[2,6,26,44,45,53,62,64,70,75,76,77,78],[4,19,25,35,36,44,45,55,61,65,69,75,76,77],[4,11,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[4,13,21,23,29,33,36,37,38,42,43,44,47,51,57,59,67,76],[1,2,3,4,5,6,7,17,18,26,27,36,45,54,62,63,73,79],[4,28,34,36,37,43,44,46,52,66,67,68,76],[4,11,15,19,25,35,36,44,45,55,61,65,69,75,76,77],[4,11,15,19,25,35,36,44,45,55,61,65,69,75,77],[2,6,10,16,18,26,27,36,45,54,62,64,70,75,76,77,78],[21,22,23,29,33,36,38,42,44,47,51,57,58,59,76],[62,71,78,79],[13,20,21,22,23,24,29,33,36,38,42,44,47,51,56,57,58,59,60,76],[2,3,4,5,6,10,16,26,27,35,36,45,62,64,70,75,77],[3,4,5,10,11,15,16,25,27,35,36,45,61,64,65,69,70,75,77],[4,11,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[2,3,4,5,10,16,27,36,45,62,64,70,75,77],[9],[13,20,23,24,36,37,43,44,56,59,60,67,76],[4,11,15,19,25,35,36,44,45,55,61,65,69,75,77],[2,4,6,10,16,18,26,27,36,45,54,62,64,70,75,77],[74],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,18,27,36,45,54,63,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,26,35,44,45,53,55,61,62,64,75,77],[2,6,10,16,18,26,27,36,45,54,62,64,70,75,76,77,78],[4,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,26,27,36,45,62,63,71,72],[21,23,29,33,47,51,57,59],[2,4,5,6,10,16,26,27,35,36,45,62,64,70,77],[4,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[2,3,4,5,6,10,16,26,35,44,45,53,62,64,70,75,77],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,26,27,36,45,62,63,71,73,79],[4,11,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[2,4,6,17,18,26,27,36,45,54,62,63,73,75,77,79],[4,11,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,76],[4,13,20,24,36,37,43,44,56,60,67],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[2,6,10,16,18,26,27,36,45,54,62,64,70,75,76,77],[2,3,4,5,6,10,16,26,27,35,36,45,62,64,70,75,77],[4,11,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,6,7,17,18,27,36,45,54,63,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[3,4,5,10,15,27,35,36,45,55,61,64,69,75,77],[4,13,14,28,34,36,37,43,44,46,52,66,67,68,76],[1,2,3,4,5,6,7,17,26,27,36,45,62,63,71,72,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[13,14,20,24,28,34,36,37,43,44,46,52,56,60,67,68],[2,6,16,18,26,27,36,45,54,62,75,76,77],[2,3,4,5,6,10,16,26,27,36,45,62,64,70,75,77],[4,11,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,7,17,27,36,45,54,63,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[4,11,15,19,25,35,36,44,45,55,61,65,69,75,77]]
private def c40b9_rows2 : List Int := [21215,21855,22091,22731,22291,24121,22331,23040,21935,24461,18350,27418,18590,24414,25953,25848,17759,28397,18559,26659,25854,24731,20121,30975,23833,25257,25971,28148,19481,30758,19737,27779,25407,24401,27149,36700,20506,25167,25573,28880,21215,31984,21215,26843,29006,22681,21215,33714,22331,28299,22881,27713,21215,30936,24206,30289,23654,22041,21215,57472,21215,22297,28946,27778,24441,32379,21215,26855,23577,29828,21215,55168,21215,23065,29796,27858,24441,32609,21215,51328,26166]
private def c40b9_cols2 : List Int := [0,-118,-6472,-9796,-10720,-9737,-6454,0,0,0,-8672,-13560,-16109,-16890,-16119,-13567,-8587,-54,-6494,-13567,-17579,-19391,-19919,-19391,-17579,-13567,-6457,-9779,-16128,-19391,-20567,-20891,-20567,-19391,-16128,-9762,-10761,-16890,-19919,-20891,-21215,-20891,-19919,-16883,-10713,-9777,-16131,-19391,-20567,-20891,-20567,-19391,-16126,-9680,-6492,-13567,-17579,-19391,-19919,-19391,-17579,-13567,-6429,-151,-8670,-13567,-16128,-16883,-16109,-13567,-8617,-91,9792,-147,0,-9738,-10725,-9743,-6325,-122,0]
set_option maxRecDepth 200000 in
private def c40b9_bands2 : List BandAny := [.b0 36 12 2 0 [35,71],.b0 40 16 0 4 [39,79],.b1 6 2 (-86) (-88) [5,11,17,23,29,41,47,53,65,77] [59,71,35] [[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80]] [[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48]] [[0],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560,570,580,590,600,610,620,630,640],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560,570,580,590,600,610,620,630,640,650,660,670,680,690,700,710,720],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560,570,580,590,600,610,620,630,640,650,660,670,680,690,700,710,720,730,740,750,760,770,780,790,800]] [[0],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288,294,300,306,312,318,324,330,336],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288,294,300,306,312,318,324,330,336,342,348,354,360,366,372,378,384],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288,294,300,306,312,318,324,330,336,342,348,354,360,366,372,378,384,390,396,402,408,414,420,426,432],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288,294,300,306,312,318,324,330,336,342,348,354,360,366,372,378,384,390,396,402,408,414,420,426,432,438,444,450,456,462,468,474,480]] 432 264,.b1 7 6 (-88) (-88) [6,13,20,27,34,41,48,55,62,69,76] [] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0,.b1 8 4 (-48) (-44) [7,15,23,31,47,55,63] [71,79,39] [[0,542,464,580,538,583,464,562,6],[21,0,59,78,97,90,135,128,173],[307,0,287,296,289,333,327,371,365],[77,96,27,134,0,172,85,209,228],[0,19,38,57,76,182,201,220,239],[934,953,972,381,0,442,1048,1067,1086],[77,96,41,134,0,172,85,210,229]] [[48,549,508,567,545,578,508,549,0],[41,0,60,61,78,79,96,97,114],[0,1,18,20,37,38,55,64,26],[173,182,69,201,0,219,122,237,246],[0,2,11,20,29,38,48,57,66],[662,671,681,20,0,35,651,638,735],[173,182,100,200,0,218,121,236,245]] [[0],[0,542,464,580,538,583,464,562,6],[21,563,542,601,620,639,658,677,670,715,708,753,711,756,690,735,179],[328,870,849,908,927,946,965,984,977,1022,1015,1060,1018,1063,1049,1043,1086,1080,1124,1118,1127,1121,1106,1100,544],[405,947,966,985,1004,1023,1042,1061,1080,1099,1118,1137,1156,1174,1194,1212,1232,1250,1269,1288,1272,1291,1277,1296,1314,1333,1352,1346,1355,1349,1334,1328,772],[405,947,966,985,1004,1023,1129,1148,1167,1186,1205,1224,1243,1262,1281,1300,1319,1338,1357,1376,1395,1414,1433,1452,1471,1489,1508,1527,1511,1530,1516,1535,1553,1572,1591,1585,1594,1588,1573,1567,1011],[1339,1881,1900,1919,1938,1957,2063,2082,2101,2120,2139,2158,2177,2196,2215,2234,2253,2272,2291,2310,2329,2348,2367,2386,2405,2424,2443,2462,2481,2500,2519,2538,2557,2575,2594,2613,2597,2616,2602,2621,2639,2658,2677,2671,2680,2674,2659,2653,2097],[1416,1958,1977,1996,2015,2034,2140,2159,2178,2197,2216,2235,2254,2273,2292,2311,2330,2349,2368,2387,2406,2425,2444,2463,2482,2501,2520,2539,2558,2577,2596,2615,2634,2653,2672,2691,2710,2729,2748,2767,2786,2804,2823,2842,2826,2845,2831,2850,2868,2887,2906,2900,2909,2903,2888,2882,2326]] [[0],[48,549,508,567,545,578,508,549,0],[89,590,549,609,610,627,628,645,646,663,664,681,675,692,646,663,114],[89,590,591,609,610,627,629,646,654,664,673,682,691,700,709,718,727,736,745,747,756,718,727,689,140],[262,763,772,782,791,800,810,819,828,837,847,855,865,874,883,892,901,910,919,928,937,946,955,964,973,982,991,993,1002,964,973,935,386],[262,763,772,782,791,800,810,819,828,837,847,855,865,874,883,892,901,910,919,928,937,946,955,964,973,982,991,994,1003,1012,1021,1030,1039,1048,1057,1059,1068,1030,1039,1001,452],[924,1425,1434,1444,1453,1463,1472,1481,1491,1500,1509,1518,1528,1536,1546,1555,1564,1573,1582,1591,1600,1609,1618,1627,1636,1645,1654,1663,1672,1681,1690,1699,1708,1717,1726,1729,1738,1747,1756,1765,1774,1783,1792,1794,1803,1765,1774,1736,1187],[1097,1598,1607,1617,1626,1636,1645,1654,1664,1673,1682,1691,1701,1710,1719,1728,1737,1746,1755,1764,1773,1782,1791,1800,1809,1818,1827,1836,1845,1854,1863,1872,1881,1890,1899,1908,1917,1926,1935,1944,1953,1962,1971,1974,1983,1992,2001,2010,2019,2028,2037,2039,2048,2010,2019,1981,1432]] 2485 1791,.b1 9 6 (-54) (-56) [8,17,26,44,53,62,80] [71,35] [[0,878,813,876,874,873,813,871,5],[183,182,181,180,0,146,176,175,83],[102,20,0,47,98,97,95,94,93],[420,316,418,219,0,217,413,309,411],[975,974,756,209,0,374,654,967,966],[162,160,159,0,134,133,155,131,130],[30,6,28,27,26,25,1,0,21]] [[48,885,879,882,881,866,879,878,0],[9,6,7,6,5,3,2,1,0],[140,137,138,137,136,135,133,0,131],[411,408,395,183,0,216,404,388,402],[988,1042,806,242,0,260,782,1035,1034],[306,282,303,224,0,151,299,298,296],[33,9,25,30,28,27,24,0,24]] [[0],[0,878,813,876,874,873,813,871,5],[183,1061,1060,1059,1058,1057,1056,1054,1053,1052,1051,1049,1048,1047,1046,954,88],[285,1163,1162,1161,1160,1159,1158,1157,1156,1155,1154,1153,1151,1150,1149,1148,1146,1145,1144,1143,1141,1140,1139,1047,181],[705,1583,1582,1581,1580,1579,1578,1577,1576,1575,1574,1573,1572,1571,1569,1568,1567,1566,1565,1564,1562,1561,1560,1559,1557,1556,1555,1554,1552,1551,1550,1458,592],[1680,2558,2557,2556,2555,2554,2553,2552,2551,2550,2549,2548,2547,2546,2545,2543,2542,2541,2540,2539,2538,2537,2535,2534,2533,2532,2531,2530,2528,2527,2526,2525,2523,2522,2521,2520,2518,2517,2516,2424,1558],[1842,2720,2719,2718,2717,2716,2715,2714,2713,2712,2711,2710,2709,2708,2707,2705,2704,2703,2702,2701,2700,2699,2697,2696,2695,2694,2693,2692,2690,2689,2688,2687,2686,2685,2683,2682,2681,2680,2678,2677,2676,2675,2673,2672,2671,2647,2646,2554,1688],[1872,2750,2749,2748,2747,2746,2745,2744,2743,2742,2741,2740,2739,2738,2737,2736,2735,2734,2733,2732,2730,2729,2728,2727,2726,2725,2724,2722,2721,2720,2719,2718,2717,2715,2714,2713,2712,2711,2710,2708,2707,2706,2705,2703,2702,2701,2700,2698,2697,2696,2694,2693,2692,2668,2667,2575,1709]] [[0],[48,885,879,882,881,866,879,878,0],[57,894,891,892,891,890,888,887,886,885,884,883,881,880,879,878,0],[197,1034,1031,1032,1031,1030,1029,1028,1027,1026,1025,1023,1022,1021,1020,1019,1018,1016,1015,1014,1013,1011,1010,1009,131],[608,1445,1442,1443,1442,1441,1440,1439,1438,1437,1436,1434,1433,1432,1431,1430,1429,1428,1427,1425,1424,1423,1422,1421,1420,1418,1417,1416,1415,1413,1412,1411,533],[1596,2433,2487,2484,2485,2484,2483,2482,2481,2480,2479,2478,2476,2475,2474,2473,2472,2471,2470,2469,2467,2466,2465,2464,2463,2462,2461,2459,2458,2457,2456,2455,2454,2452,2451,2450,2449,2447,2446,2445,1567],[1902,2739,2793,2790,2791,2790,2789,2788,2787,2786,2785,2784,2782,2781,2780,2779,2778,2777,2776,2775,2773,2772,2771,2770,2769,2768,2767,2765,2764,2763,2762,2761,2760,2759,2757,2756,2755,2754,2753,2752,2750,2749,2748,2747,2745,2744,2743,2741,1863],[1935,2772,2826,2823,2824,2823,2822,2821,2820,2819,2818,2817,2816,2815,2814,2812,2811,2810,2809,2808,2807,2806,2805,2803,2802,2801,2800,2799,2798,2797,2795,2794,2793,2792,2791,2790,2789,2787,2786,2785,2784,2783,2782,2780,2779,2778,2777,2776,2774,2773,2772,2771,2769,2768,2767,2765,1887]] 2722 2798,.b1 10 4 (-48) (-44) [9,19,29,49,69] [59,79,39] [[0,204,195,153,140,156,195,211,6],[0,204,712,780,984,1331,1708,1760,1799],[0,377,712,792,996,1492,1708,2216,2232],[28,44,60,99,0,67,58,74,90],[693,709,659,611,595,611,0,739,755]] [[49,195,179,137,147,134,186,195,0],[0,228,374,644,636,906,988,943,927],[0,147,262,408,678,824,1052,1967,1951],[174,158,139,175,0,190,174,158,166],[697,705,625,577,561,577,0,705,689]] [[0],[0,204,195,153,140,156,195,211,6],[0,204,712,916,984,1331,1708,1912,1964,2003,1994,1952,1939,1955,1994,2010,1805],[0,377,712,1089,1424,1628,1708,2216,2420,2928,3132,3200,3547,3924,4128,4180,4219,4235,4226,4184,4171,4210,4226,4242,4037],[28,405,740,1117,1452,1656,1736,2244,2448,2956,3160,3228,3575,3952,4156,4208,4247,4263,4279,4318,4334,4325,4302,4293,4309,4325,4341,4293,4309,4300,4316,4332,4127],[721,1098,1433,1810,2145,2349,2429,2937,3141,3649,3853,3921,4268,4645,4849,4901,4940,4956,4972,5011,5027,5043,5034,5011,5002,5018,5057,5073,5089,5080,5057,5048,5064,5080,5096,5048,5064,5055,5071,5087,4882]] [[0],[49,195,179,137,147,134,186,195,0],[49,277,423,693,839,955,1101,1183,1167,1125,1135,1122,1174,1183,1138,1122,927],[49,277,424,693,840,986,1102,2016,2244,2390,2660,2806,2922,3068,3150,3134,3118,3102,3089,3141,3150,3134,3089,3073,2878],[223,451,598,867,1014,1160,1276,2190,2418,2564,2834,2980,3096,3242,3324,3308,3292,3325,3309,3340,3324,3308,3316,3325,3331,3340,3324,3308,3316,3300,3255,3239,3044],[920,1148,1295,1564,1711,1857,1973,2887,3115,3261,3531,3677,3793,3939,4021,4029,4013,4022,4030,4037,4045,4029,4013,4022,4030,4037,4045,4029,4013,4021,4030,4036,4045,4029,4013,4021,4005,3989,3944,3928,3733]] 5002 4013,.b1 11 10 (-56) (-56) [10,21,32,43,54,65,76] [] [[0,1942,2027,2027,2027,2027,2027,1936,6],[0,126,126,126,126,126,126,126,35],[354,424,424,424,0,395,424,424,333],[124,57,0,124,83,124,124,48,124],[0,267,267,249,267,251,267,267,6],[40,40,0,0,0,0,0,40,40],[0,200,200,158,160,160,200,200,3]] [[49,1949,2034,2034,2034,2034,2034,1943,0],[6,91,91,91,91,91,91,91,0],[312,397,313,371,0,397,397,397,352],[172,172,0,172,72,172,54,112,172],[49,274,274,256,274,247,274,274,0],[40,40,0,0,0,0,0,40,40],[48,210,210,170,170,158,210,210,0]] [[0],[0,1942,2027,2027,2027,2027,2027,1936,6],[0,1942,2068,2153,2153,2153,2153,2153,2153,2153,2153,2153,2153,2153,2062,1971,41],[354,2296,2422,2507,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2577,2486,2395,2304,374],[478,2420,2546,2631,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2701,2610,2519,2428,498],[478,2420,2687,2813,2898,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2877,2786,2695,2434,504],[518,2460,2727,2853,2938,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,2917,2826,2735,2474,544],[518,2460,2727,2927,3053,3138,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3208,3117,3026,2935,2738,2477,547]] [[0],[49,1949,2034,2034,2034,2034,2034,1943,0],[55,1955,2040,2125,2125,2125,2125,2125,2125,2125,2125,2125,2125,2125,2034,1943,0],[367,2267,2352,2437,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2522,2477,2386,2295,352],[539,2439,2524,2609,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2694,2649,2558,2467,524],[588,2488,2713,2798,2883,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2923,2832,2741,2467,524],[628,2528,2753,2838,2923,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,3008,2963,2872,2781,2507,564],[676,2576,2801,2963,3048,3133,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3173,3082,2991,2781,2507,564]] 3208 3218,.b1 13 12 (-48) (-48) [12,25,38,51,64,77] [] [[0,1886,1939,1915,1915,1915,1939,1880,6],[0,53,53,29,53,29,53,53,53],[700,724,700,0,60,576,639,724,700],[98,62,0,98,17,98,27,98,98],[0,201,201,159,161,161,201,201,6],[192,192,48,0,48,96,144,192,192]] [[48,1893,1946,1922,1922,1922,1946,1886,0],[24,24,24,0,24,0,24,24,24],[598,651,515,434,0,492,581,651,585],[161,122,0,161,51,161,58,161,161],[48,210,210,167,167,158,210,210,0],[192,192,144,96,48,0,48,192,192]] [[0],[0,1886,1939,1915,1915,1915,1939,1880,6],[0,1886,1939,1992,1992,1968,1992,1992,1992,1992,1992,1968,1992,1992,1992,1933,59],[700,2586,2639,2692,2716,2716,2692,2716,2716,2716,2716,2716,2692,2716,2716,2716,2716,2716,2692,2716,2716,2716,2692,2633,759],[798,2684,2737,2790,2814,2814,2790,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2814,2790,2731,857],[798,2684,2885,2938,2991,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,3015,2991,2932,2737,863],[990,2876,3077,3130,3183,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3207,3183,3124,2929,1055]] [[0],[48,1893,1946,1922,1922,1922,1946,1886,0],[72,1917,1970,1970,1970,1946,1970,1970,1970,1970,1970,1946,1970,1970,1970,1910,24],[670,2515,2568,2621,2621,2621,2597,2621,2621,2621,2621,2621,2597,2621,2621,2621,2621,2621,2597,2621,2621,2621,2561,2495,609],[831,2676,2729,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2782,2722,2656,770],[879,2724,2886,2939,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2932,2866,2656,770],[1071,2916,3078,3131,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3184,3124,3058,2848,962]] 3207 3184,.b1 14 6 (-40) (-40) [13,27,41,55,69] [] [[0,216,214,175,188,174,214,223,6],[385,336,384,196,0,283,419,396,393],[13,25,2,0,1,1,10,35,36],[4,14,26,2,0,2,11,23,35],[2647,2657,1961,733,0,433,2594,2666,2668]] [[48,224,215,172,195,170,221,224,0],[288,291,290,280,0,262,265,221,291],[50,53,31,21,0,3,6,30,32],[71,49,39,18,0,2,26,50,28],[2158,2160,1464,600,0,535,2065,2137,2140]] [[0],[0,216,214,175,188,174,214,223,6],[385,601,599,600,598,559,599,635,633,610,607,593,633,642,619,616,399],[398,614,626,624,625,623,612,648,660,658,635,636,646,658,670,671,669,646,643,668,677,678,655,652,435],[402,618,630,640,652,650,651,652,664,674,686,684,661,662,674,684,696,697,695,672,682,694,705,706,704,681,691,703,712,713,690,687,470],[3049,3265,3277,3287,3299,3309,3307,3308,3311,3321,3333,3343,3341,3318,3321,3331,3343,3353,3354,3352,3329,3341,3352,3362,3364,3365,3363,3350,3360,3371,3373,3374,3372,3357,3369,3378,3380,3381,3358,3355,3138]] [[0],[48,224,215,172,195,170,221,224,0],[336,512,515,514,505,495,509,512,515,515,506,483,486,489,512,515,291],[386,562,565,568,567,558,559,562,565,568,568,559,537,539,562,565,568,547,538,516,519,542,545,547,323],[457,633,636,639,638,629,630,633,636,639,639,630,608,610,633,636,639,618,609,587,590,613,616,618,597,588,566,569,592,595,597,575,351],[2615,2791,2794,2797,2799,2798,2789,2791,2794,2797,2799,2799,2790,2769,2791,2794,2797,2799,2779,2770,2748,2771,2774,2776,2779,2758,2749,2727,2750,2753,2756,2758,2737,2728,2706,2729,2732,2735,2737,2715,2491]] 3329 2748,.b1 15 8 (-40) (-40) [14,29,44,74] [59] [[32,0,32,0,35,3,32,5,37],[0,35,3,35,3,37,5,306,274],[32,0,35,3,32,3,38,6,35],[61,34,64,32,0,32,66,34,66]] [[71,44,37,0,32,5,37,11,22],[39,58,26,26,0,32,5,37,11],[65,39,60,28,27,0,32,5,37],[97,65,84,32,0,32,64,37,69]] [[0],[32,0,32,0,35,3,32,5,37],[32,67,35,67,35,70,38,338,306,338,306,341,309,338,311,343,311],[64,99,67,102,70,102,70,370,338,373,341,373,341,376,344,376,346,379,347,376,349,381,349,378,346],[125,160,133,163,136,166,136,431,404,434,407,437,407,437,410,440,410,440,413,443,411,442,415,445,413,445,415,447,415,447,415,444,412]] [[0],[71,44,37,0,32,5,37,11,22],[110,129,102,97,71,103,76,108,82,80,48,69,43,74,48,59,33],[175,194,170,189,162,168,142,173,147,168,142,140,109,140,114,145,119,119,93,106,80,111,85,96,70],[272,291,267,286,259,273,246,270,244,265,239,258,231,237,211,242,216,237,211,209,178,209,183,214,188,188,162,175,149,180,154,165,139]] 411 178,.b1 16 8 (-40) (-24) [15,31,47,63] [79] [[146,128,96,96,64,50,20,0,0],[160,128,110,96,64,64,32,14,0],[146,114,18,82,64,32,32,0,0],[160,128,96,96,64,64,32,14,0]] [[136,96,64,45,52,32,28,0,15],[136,104,104,84,52,67,28,0,15],[136,101,69,84,52,33,32,0,16],[137,105,73,84,52,68,32,0,16]] [[0],[146,128,96,96,64,50,20,0,0],[306,288,256,256,224,210,192,160,160,128,114,96,64,64,32,14,0],[452,434,402,402,370,356,338,320,306,288,260,256,224,210,192,160,160,128,114,96,64,64,32,14,0],[612,594,562,562,530,516,498,480,466,448,420,416,384,370,352,324,320,288,274,256,224,224,192,178,160,128,128,96,78,64,32,14,0]] [[0],[136,96,64,45,52,32,28,0,15],[272,240,240,220,188,203,164,136,151,119,119,99,67,82,43,15,30],[408,376,376,356,324,339,304,273,288,256,256,236,204,219,183,152,167,135,135,115,83,98,62,31,46],[545,513,513,493,461,476,444,444,425,393,407,373,341,356,324,324,304,272,287,252,220,235,203,203,183,151,166,131,99,114,78,47,62]] 224 341,.b1 17 16 (-32) (-32) [16,33,50,67] [] [[0,2110,2253,2253,2234,2253,2253,2104,6],[0,143,143,165,165,165,145,165,80],[0,598,605,605,568,605,605,605,5],[64,51,0,64,0,64,0,51,64]] [[48,2117,2279,2279,2241,2279,2279,2110,0],[0,161,123,123,94,161,159,159,36],[48,605,461,603,575,600,461,603,0],[79,77,13,77,13,74,10,0,64]] [[0],[0,2110,2253,2253,2234,2253,2253,2104,6],[0,2110,2253,2396,2396,2418,2418,2418,2418,2418,2418,2418,2418,2418,2333,2184,86],[0,2110,2708,2851,2994,3001,3016,3023,3023,3023,3023,3023,3023,3023,3023,3023,3023,3023,3023,3023,3023,2938,2789,2189,91],[64,2174,2772,2915,3058,3065,3080,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3087,3002,2853,2253,155]] [[0],[48,2117,2279,2279,2241,2279,2279,2110,0],[48,2117,2279,2440,2440,2402,2440,2440,2440,2438,2440,2440,2438,2438,2315,2146,36],[96,2165,2722,2884,3045,3045,3043,3045,3045,3045,3043,3045,3045,3043,3043,3043,3041,3043,3043,3041,3041,2918,2749,2146,36],[175,2244,2801,2963,3124,3124,3122,3124,3124,3124,3122,3124,3124,3122,3122,3122,3120,3122,3122,3120,3120,3120,3118,3118,3115,3115,3107,3105,3105,2982,2813,2210,100]] 3087 3120,.b1 19 18 (-32) (-32) [18,37,56,75] [] [[0,1886,1949,1923,1947,1925,1949,1879,5],[0,24,0,22,0,24,2,26,0],[0,374,296,374,308,376,296,374,5],[41,65,25,47,26,61,0,65,41]] [[48,1893,1967,1943,1953,1943,1967,1886,0],[0,148,124,83,84,148,138,162,130],[49,381,304,381,315,372,304,381,0],[48,72,48,72,0,72,48,33,62]] [[0],[0,1886,1949,1923,1947,1925,1949,1879,5],[0,1886,1949,1973,1949,1971,1949,1973,1951,1975,1949,1973,1951,1975,1949,1879,5],[0,1886,2260,2323,2347,2323,2347,2325,2349,2325,2349,2325,2349,2327,2351,2325,2349,2327,2351,2325,2349,2323,2253,1884,10],[41,1927,2301,2364,2388,2412,2388,2412,2390,2414,2390,2414,2390,2414,2392,2416,2390,2414,2392,2416,2392,2416,2392,2414,2392,2416,2392,2414,2390,2364,2294,1925,51]] [[0],[48,1893,1967,1943,1953,1943,1967,1886,0],[48,1893,2041,2115,2091,2101,2091,2115,2105,2129,2105,2115,2105,2129,2097,2016,130],[97,1942,2274,2422,2496,2472,2496,2472,2496,2486,2510,2486,2510,2486,2510,2486,2510,2486,2501,2486,2510,2478,2397,2016,130],[145,1990,2322,2470,2544,2568,2544,2568,2544,2568,2558,2582,2558,2582,2558,2582,2558,2582,2572,2582,2572,2582,2572,2582,2572,2582,2563,2548,2572,2540,2459,2078,192]] 2390 2558,.b1 20 8 (-16) (-12) [19] [59,79,39] [[2048,1568,1152,800,512,288,128,32,0]] [[1152,800,512,288,128,32,0,32,128]] [[0],[2048,1568,1152,800,512,288,128,32,0]] [[0],[1152,800,512,288,128,32,0,32,128]] 0 0,.b1 30 8 (-16) (-16) [29] [59] [[2048,1568,1152,800,512,288,128,32,0]] [[2048,1568,1152,800,512,288,128,32,0]] [[0],[2048,1568,1152,800,512,288,128,32,0]] [[0],[2048,1568,1152,800,512,288,128,32,0]] 0 0,.b2 18 6 2 0 184 17 53 [71,35] [(2,193),(6,158),(10,159),(16,47),(18,207),(26,137),(27,136),(36,173),(45,149),(54,173),(62,76),(64,108),(70,28),(75,132),(76,0)] [(1,155),(2,179),(3,171),(4,99),(5,75),(6,99),(7,59),(17,11),(26,35),(27,142),(36,70),(45,46),(62,0),(63,121),(71,72),(73,73),(79,38)],.b2 24 8 8 8 660 23 47 [71] [(1,212),(2,564),(3,468),(4,436),(5,468),(6,564),(7,724),(17,1172),(18,32),(26,1204),(27,0),(36,32),(45,128),(54,288),(62,1204),(63,448),(73,832),(79,1300)] [(1,384),(2,372),(3,340),(4,372),(5,468),(6,628),(7,788),(17,1172),(26,1140),(27,0),(36,32),(45,128),(62,1376),(63,512),(71,1536),(72,736)],.b2 28 12 0 0 207 27 55 [] [(2,130),(6,136),(10,130),(16,114),(18,155),(26,114),(27,255),(36,310),(45,166),(54,118),(62,52),(64,68),(70,96),(75,25),(76,169),(77,48),(78,0)] [(2,207),(4,38),(6,230),(17,137),(18,155),(26,89),(27,203),(36,285),(45,141),(54,93),(62,0),(63,141),(73,119),(75,119),(77,125),(79,125)],.b2 29 28 0 0 3740 28 57 [] [(21,2650),(22,2631),(23,2650),(29,2650),(33,2650),(36,49),(38,2631),(42,2631),(44,0),(47,2650),(51,2650),(57,2650),(58,2631),(59,2650),(76,13)] [(4,7),(13,1221),(20,1202),(24,1202),(36,49),(37,1221),(43,1215),(44,0),(56,1202),(60,1202),(67,1215)],.b2 31 30 0 0 3428 30 61 [] [(13,2229),(20,2354),(21,2474),(22,2438),(23,2474),(24,2354),(29,2474),(33,2474),(36,48),(38,2438),(42,2438),(44,0),(47,2474),(51,2474),(56,2354),(57,2474),(58,2438),(59,2474),(60,2354),(76,12)] [(4,7),(13,1109),(14,1062),(20,1074),(24,1074),(28,1071),(34,1071),(36,48),(37,1109),(43,1102),(44,0),(46,1074),(52,1069),(56,1074),(60,1074),(66,1071),(67,1102),(68,1052)],.b2 32 16 0 0 76 31 63 [] [(2,125),(3,61),(4,125),(5,0),(6,129),(10,40),(16,4),(26,121),(27,26),(35,57),(36,82),(45,18),(62,113),(64,38),(70,35),(75,14),(77,14)] [(2,126),(3,62),(4,126),(5,0),(6,126),(10,41),(16,5),(26,122),(27,27),(35,58),(36,82),(45,18),(62,114),(64,39),(70,36),(75,11),(77,15)],.b2 33 20 0 0 288 32 65 [] [(3,325),(4,640),(5,240),(10,85),(11,156),(15,80),(16,0),(25,80),(27,297),(35,240),(36,723),(45,323),(61,80),(64,83),(65,163),(69,80),(70,30),(75,288),(77,270)] [(1,338),(2,98),(3,18),(4,80),(5,0),(6,80),(7,285),(17,285),(18,288),(27,368),(36,128),(45,48),(54,128),(63,368),(73,368),(79,283)],.b2 34 16 0 0 277 33 67 [] [(4,114),(11,178),(14,95),(15,149),(19,146),(25,149),(28,82),(34,85),(36,85),(44,0),(46,85),(52,82),(55,149),(61,146),(65,163),(66,120),(68,63),(69,127),(76,39)] [(3,278),(4,238),(5,221),(10,195),(15,15),(27,259),(35,256),(36,277),(45,256),(55,0),(61,77),(64,192),(69,15),(75,219),(77,227)],.b2 35 24 0 0 206 34 69 [] [(2,44),(3,260),(4,147),(5,200),(10,172),(16,86),(27,242),(36,189),(45,240),(62,0),(64,169),(70,116),(75,201),(77,206)] [(1,186),(2,96),(3,0),(4,96),(5,5),(6,101),(7,91),(17,133),(26,62),(27,302),(36,590),(45,600),(62,60),(63,165),(71,130),(72,312),(73,133),(79,130)],.b2 37 36 0 0 2659 36 73 [] [(13,1893),(20,1969),(23,1945),(24,1969),(36,48),(37,1893),(43,1886),(44,0),(56,1969),(59,1945),(60,1969),(67,1886),(76,12)] [(13,773),(14,774),(20,690),(24,690),(28,783),(34,783),(36,48),(37,773),(43,766),(44,0),(46,786),(52,781),(56,690),(60,690),(67,766),(68,764)],.b2 38 18 0 0 118 37 75 [] [(4,126),(11,153),(15,146),(19,160),(25,146),(35,15),(36,250),(44,72),(45,158),(55,158),(61,144),(65,158),(69,144),(75,60),(77,0)] [(2,46),(3,118),(4,38),(5,58),(6,27),(10,46),(16,0),(26,32),(27,118),(36,46),(45,103),(62,30),(64,44),(70,30),(75,64),(77,64)],.b2 39 24 0 0 371 38 77 [] [(2,85),(4,768),(6,0),(10,85),(16,0),(18,24),(26,0),(27,949),(36,851),(45,371),(54,83),(62,33),(64,83),(70,30),(75,371),(77,318)] [(1,437),(2,149),(3,53),(4,96),(5,0),(7,384),(17,384),(27,434),(36,722),(45,467),(54,371),(63,467),(73,467),(79,382)],.b3 12 4 (-6) (-8) 3444 11 23 47 [59,71,35] [(2,242),(6,202),(16,201),(26,176),(35,292),(44,174),(45,331),(53,191),(62,111),(70,175),(75,248),(76,170),(77,242),(78,0)] [(1,1517),(2,917),(3,383),(4,0),(5,294),(6,841),(7,793),(17,729),(18,1501),(26,225),(27,852),(36,484),(45,665),(54,1166),(62,119),(63,1191),(73,794),(79,207)] [(1,2665),(2,1669),(3,567),(4,0),(5,402),(6,1373),(7,2157),(17,1801),(26,924),(27,853),(36,317),(45,630),(62,446),(63,2404),(71,1332),(72,2540)] [[-1,-1,-1,1759,-1,625,242,1719,1119,1035,202,496,-1,995,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,1718,1118,971,201,495,1042,994,-1,-1],[-1,-1,1743,-1,-1,-1,1703,-1,-1,1693,1093,559,176,470,1017,969,-1],[-1,-1,1094,-1,-1,-1,1054,1702,-1,1809,1209,675,292,586,1133,1085,905],[-1,-1,726,-1,-1,-1,686,1053,1677,1691,1091,557,174,468,1015,967,1021],[-1,1848,1248,714,331,625,1172,1124,1793,1708,1108,574,191,485,1032,984,903],[-1,-1,1408,-1,-1,-1,1368,866,1675,1628,1028,494,111,405,952,904,920],[1832,-1,1433,-1,-1,-1,1393,1367,1692,1092,558,175,469,1016,968,320,840],[1183,-1,-1,1036,1765,1687,1759,1517,1612,1089,1041,1083,1035,793,-1,904,336],[815,-1,-1,-1,-1,-1,-1,1676,1458,-1,-1,977,899,971,729,400,411],[-1,-1,-1,1749,1671,1743,1501,1027,1483,970,-1,473,395,467,225,383,293],[1497,-1,-1,1100,1022,1094,852,659,1365,1086,-1,-1,-1,-1,-1,499,310],[1522,-1,-1,732,654,726,484,840,1382,968,-1,-1,-1,-1,-1,381,-1],[-1,1125,-1,913,835,907,665,1341,1302,985,-1,-1,-1,-1,-1,398,-1],[-1,-1,-1,1414,1336,1408,1166,1366,-1,905,-1,367,289,361,119,318,-1],[-1,-1,-1,1439,1361,1433,1191,-1,969,-1,-1,-1,-1,-1,382,-1,-1],[-1,-1,-1,-1,1042,964,1036,794,-1,-1,455,377,449,207,-1,-1,-1]],.b3 21 12 0 0 1617 20 41 62 [] [(4,35),(19,38),(25,38),(35,25),(36,76),(44,28),(45,40),(55,38),(61,38),(65,38),(69,38),(75,0),(76,40),(77,6)] [(1,1362),(2,1073),(3,405),(4,12),(5,353),(6,1058),(7,1235),(17,1260),(18,1078),(27,360),(36,0),(45,338),(54,1031),(63,1316),(73,1294),(79,1260)] [(2,342),(6,328),(10,237),(16,135),(18,364),(26,336),(27,316),(36,0),(45,181),(54,367),(62,313),(64,264),(70,195),(75,226),(76,274),(77,305)] [[-1,-1,-1,-1,-1,1397,1108,440,-1,388,1093,1270,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,1295,-1,-1,-1,-1],[-1,-1,1400,1111,1113,50,391,1096,1400,1111,443,50,391,1096,1273,-1,-1],[-1,-1,-1,-1,395,-1,-1,-1,-1,1387,1098,430,37,378,1083,1298,-1],[-1,1438,1149,481,88,429,1134,1311,-1,1390,1101,433,40,381,1086,1263,1285],[-1,1402,1113,445,373,393,1098,1275,1336,-1,-1,-1,-1,-1,-1,-1,1288],[1154,38,1400,1111,1066,50,391,1096,1400,1111,443,50,391,1096,1273,-1,-1],[1118,376,-1,1400,1351,443,50,1400,1111,1298,50,391,1096,1273,-1,1298,-1],[400,1116,-1,-1,1362,1402,1368,1116,411,1058,1298,1295,1241,-1,1298,-1,-1],[414,1354,1116,-1,-1,-1,1116,1354,1056,-1,-1,1260,1300,1266,-1,-1,-1],[1107,38,1332,1078,1118,1084,398,38,1341,-1,-1,-1,-1,-1,1298,-1,-1],[1392,376,38,360,400,366,38,376,1344,1319,-1,-1,-1,-1,-1,1285,-1],[1356,1370,376,0,40,6,376,1336,-1,1322,-1,-1,-1,-1,-1,1288,-1],[-1,1354,1069,338,378,344,1069,1354,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,1354,1031,1071,1037,1354,-1,1332,-1,-1,-1,-1,-1,1298,-1,-1],[-1,-1,-1,1332,1356,1322,-1,1332,-1,1298,-1,-1,-1,1298,-1,-1,-1],[-1,-1,-1,-1,1294,1334,1300,-1,-1,-1,1260,1300,1266,-1,-1,-1,-1]],.b3 22 10 0 0 1776 21 43 65 [] [(4,42),(11,104),(14,11),(15,121),(19,111),(25,111),(28,20),(34,20),(36,42),(44,0),(46,23),(52,18),(55,111),(61,111),(65,111),(66,20),(68,1),(69,111),(76,13)] [(2,386),(3,406),(4,386),(5,346),(6,313),(10,393),(26,322),(35,372),(44,320),(45,386),(53,289),(55,0),(61,61),(62,171),(64,400),(75,347),(77,352)] [(1,1415),(2,1224),(3,531),(4,23),(5,478),(6,1202),(7,1318),(17,1357),(18,1048),(27,151),(36,0),(45,450),(54,1168),(63,1358),(73,1340),(79,1368)] [[-1,-1,-1,-1,-1,-1,428,448,-1,388,355,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,490,510,490,450,507,527,507,467,434,-1,-1,-1,-1],[-1,-1,-1,497,517,497,457,514,-1,497,517,497,457,424,-1,-1,-1],[-1,-1,504,406,426,406,366,333,504,406,426,406,414,333,443,-1,-1],[-1,-1,428,448,428,388,355,-1,413,433,476,406,386,383,493,433,-1],[-1,435,-1,409,429,409,369,336,-1,483,424,404,364,331,441,483,-1],[-1,-1,490,497,517,497,507,424,411,497,517,497,457,424,410,431,322],[-1,497,504,104,497,517,497,497,504,517,497,457,424,182,292,400,372],[-1,406,111,504,413,-1,411,521,399,433,326,-1,-1,-1,172,433,-1],[428,-1,511,-1,-1,451,-1,456,511,483,433,473,-1,323,433,483,289],[-1,409,420,-1,458,-1,463,404,420,431,483,392,463,373,483,431,171],[-1,497,23,-1,367,-1,372,497,84,400,431,340,385,321,431,400,-1],[-1,-1,497,406,-1,394,497,-1,418,282,400,347,333,352,400,282,-1],[-1,-1,511,111,399,-1,375,111,511,172,365,191,370,172,282,-1,-1],[-1,-1,-1,511,458,13,463,511,-1,-1,458,74,463,-1,-1,-1,-1],[-1,-1,-1,-1,-1,458,367,463,372,458,353,463,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,360,-1,365,-1,-1,-1,-1,-1,-1,-1]],.b3 23 22 0 0 3642 22 45 68 [] [(4,7),(13,2061),(21,2210),(23,2210),(29,2210),(33,2210),(36,49),(37,2061),(38,2151),(42,2151),(43,2055),(44,0),(47,2210),(51,2210),(57,2210),(59,2210),(67,2055),(76,13)] [(4,7),(13,941),(14,919),(20,882),(24,882),(28,928),(34,928),(36,49),(37,941),(43,935),(44,0),(46,930),(52,925),(56,882),(60,882),(66,928),(67,935),(68,908),(76,13)] [(4,7),(13,549),(14,582),(28,591),(34,591),(36,48),(37,549),(43,542),(44,0),(46,594),(52,589),(66,591),(67,542),(68,572),(76,12)] [[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,2068,926,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,889,2217,-1,2980,889,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,935,2943,3151,3129,3151,3129,935,-1,-1,-1,-1,-1],[-1,-1,-1,-1,56,3092,3151,3129,-1,3092,3151,3129,7,-1,-1,-1,-1],[-1,-1,-1,-1,3138,3002,3138,3070,3092,-1,3138,3070,3138,919,-1,-1,-1],[-1,-1,931,3138,3151,2991,3151,3138,3033,3138,3151,3129,3145,3138,882,-1,-1],[-1,977,2989,3151,3140,-1,3140,3151,3129,3151,3135,-1,3135,3145,2983,928,-1],[-1,2110,2200,3140,-1,3092,2200,3140,2996,3138,2151,3092,-1,3138,2151,2055,-1],[-1,979,2991,3151,3138,-1,3138,3151,3138,3145,3138,-1,3138,3145,2980,925,-1],[-1,-1,931,3140,3151,3138,3151,3140,3033,3138,3145,3118,3145,3135,882,-1,-1],[-1,-1,-1,977,3140,3079,3140,3059,3092,3079,3135,3059,3135,908,-1,-1,-1],[-1,-1,-1,-1,62,3138,3145,3118,-1,3138,3145,3118,13,-1,-1,-1,-1],[-1,-1,-1,-1,-1,943,3138,3145,3138,3145,3118,938,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,895,2983,-1,2963,895,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,941,2068,921,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]],.b3 25 20 0 0 922 24 49 74 [] [(4,7),(28,495),(34,495),(36,48),(37,437),(43,437),(44,0),(46,498),(52,493),(66,495),(67,430),(68,476),(76,12)] [(2,166),(4,121),(5,56),(6,113),(10,115),(16,30),(26,92),(27,43),(35,34),(36,17),(45,73),(62,66),(64,83),(70,30),(77,0)] [(2,452),(6,453),(16,248),(18,458),(26,449),(27,187),(36,5),(45,185),(54,453),(62,418),(75,176),(76,0),(77,181)] [[-1,-1,-1,-1,-1,-1,173,-1,-1,63,120,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,122,-1,-1,-1,-1,-1,37,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,99,-1,-1,-1,-1],[-1,-1,-1,661,50,616,551,608,-1,661,-1,616,551,608,-1,-1,-1],[-1,-1,610,603,169,558,493,550,610,603,166,558,493,550,525,-1,-1],[-1,163,552,664,80,619,554,611,552,659,-1,614,549,606,467,587,-1],[-1,538,613,-1,-1,-1,-1,538,608,529,-1,-1,73,-1,523,529,92],[91,512,-1,-1,-1,661,596,642,551,608,543,589,-1,-1,-1,585,34],[-1,568,-1,-1,610,545,591,568,133,532,525,460,506,-1,-1,527,-1],[121,515,-1,-1,-1,127,-1,510,73,561,-1,587,522,568,-1,561,-1],[-1,571,578,538,473,519,-1,566,578,503,-1,529,464,510,525,503,66],[-1,131,520,512,447,493,495,78,520,564,-1,-1,495,-1,467,559,-1],[-1,-1,581,568,503,549,437,-1,576,-1,-1,-1,437,0,523,-1,-1],[-1,-1,-1,-1,85,-1,498,-1,-1,-1,-1,561,496,542,-1,-1,-1],[-1,-1,-1,-1,578,513,559,-1,-1,-1,525,460,506,-1,-1,-1,-1],[-1,-1,-1,-1,-1,95,-1,-1,495,430,476,42,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,12,-1,-1,-1,-1,-1,-1,-1]],.b3 26 12 0 0 2476 25 51 77 [] [(4,95),(11,134),(15,141),(19,141),(25,141),(35,24),(36,84),(44,35),(45,39),(55,141),(61,141),(65,141),(69,141),(75,0),(76,48),(77,5)] [(2,181),(3,117),(4,74),(5,57),(6,105),(10,144),(16,19),(26,103),(35,82),(44,38),(45,97),(53,0),(62,48),(64,106),(70,19),(75,58),(77,63)] [(1,2382),(2,1927),(3,1106),(4,601),(5,1184),(7,2285),(17,2324),(27,791),(36,0),(45,641),(54,1679),(63,2325),(73,2307),(79,2335)] [[-1,-1,-1,-1,-1,-1,276,212,-1,152,200,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,315,251,208,191,322,258,215,198,246,-1,-1,-1,-1],[-1,-1,-1,322,258,215,198,285,-1,322,258,215,198,246,-1,-1,-1],[-1,-1,285,-1,-1,-1,-1,-1,285,-1,237,141,177,81,244,-1,-1],[-1,-1,265,201,158,141,189,-1,-1,244,216,152,133,92,223,244,-1],[-1,228,220,156,192,96,144,103,-1,223,172,-1,95,-1,179,223,127],[-1,183,231,322,258,215,238,246,187,322,258,215,198,246,141,179,138],[-1,238,285,-1,322,258,215,238,322,258,215,198,246,-1,189,141,117],[-1,-1,-1,285,-1,181,229,285,122,244,153,110,-1,160,-1,244,24],[181,-1,247,-1,144,192,149,197,247,223,244,204,24,-1,244,223,72],[-1,-1,-1,-1,199,-1,204,-1,132,179,223,103,204,108,223,179,83],[-1,238,-1,-1,-1,-1,-1,238,87,141,179,82,130,87,179,141,-1],[-1,145,238,142,-1,147,238,58,-1,189,141,93,86,98,141,189,-1],[-1,-1,247,97,145,102,-1,-1,247,-1,189,0,48,5,189,-1,-1],[-1,-1,-1,247,199,-1,204,247,-1,160,199,48,204,160,-1,-1,-1],[-1,-1,-1,-1,106,199,111,204,-1,199,19,204,24,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,106,63,111,-1,-1,-1,-1,-1,-1,-1]],.b3 27 18 0 0 416 26 53 80 [] [(4,64),(11,68),(15,81),(19,95),(25,232),(35,138),(36,105),(44,66),(45,94),(55,5),(61,137),(65,0),(69,8),(75,61),(77,69)] [(1,304),(2,205),(3,99),(4,0),(5,107),(6,269),(7,258),(17,347),(26,275),(27,119),(36,41),(45,30),(62,346),(63,374),(71,274),(73,350),(79,335)] [(4,48),(11,0),(15,7),(19,1),(25,10),(35,70),(36,89),(44,50),(45,78),(55,28),(61,37),(65,14),(69,14),(75,46),(77,53)] [[-1,-1,-1,-1,-1,368,269,163,-1,171,333,322,-1,-1,-1,-1,-1],[-1,-1,-1,372,273,167,68,385,337,326,81,188,411,339,-1,-1,-1],[-1,-1,399,300,194,95,202,364,536,437,415,232,339,501,490,-1,-1],[-1,-1,-1,-1,183,-1,-1,-1,-1,442,343,237,138,245,407,579,-1],[-1,409,310,204,105,212,374,363,-1,370,271,165,66,173,335,507,485],[-1,398,299,193,94,201,363,352,452,-1,-1,-1,-1,-1,-1,-1,413],[-1,136,309,210,104,5,112,274,441,342,236,137,410,406,395,-1,341],[224,125,-1,304,438,99,0,312,369,352,414,115,338,266,427,484,-1],[213,-1,442,-1,365,414,455,274,168,441,347,399,327,-1,355,578,-1],[135,469,-1,418,-1,-1,-1,606,96,403,275,408,-1,416,283,506,484],[-1,46,445,-1,-1,-1,127,178,582,-1,-1,336,-1,344,567,-1,412],[479,35,41,180,-1,188,49,167,440,488,-1,-1,-1,-1,-1,473,340],[468,455,30,102,-1,110,38,440,368,416,-1,-1,-1,-1,-1,483,-1],[-1,444,-1,91,-1,99,-1,511,-1,279,346,-1,-1,-1,354,411,-1],[-1,-1,374,-1,-1,-1,382,-1,487,-1,274,407,-1,415,472,-1,-1],[-1,-1,-1,435,-1,443,-1,358,-1,335,-1,335,-1,343,-1,-1,-1],[-1,-1,-1,-1,411,-1,419,-1,-1,-1,396,-1,404,-1,-1,-1,-1]]]
set_option maxRecDepth 200000 in
private def c40b9_menus2 : List (List Nat) := [[],[],[],[],[],[2],[3],[4],[5],[6],[7],[2,28],[8],[3,9],[10],[4,11],[12],[2,5,16],[13],[6,14],[3,29],[7,30],[31],[2,4,17,28],[32],[8,33],[5,34],[3,9,18],[19],[2,6,10,15],[20],[4,11,21],[7,22],[12,23],[3,24],[],[25],[13,26],[8,27],[],[],[2,3,9,29],[],[7,30],[5,10],[31],[],[2,4,11,17,28],[3],[6,32],[12],[8,33],[],[2,5,16,34],[7],[3,4,9,18],[13],[19],[],[],[],[20],[3,5,29],[4,11,21],[8],[2,7,22,30],[],[12,23],[31],[3,6,9,24],[],[],[],[25],[10,32],[13,26],[3,7],[2,8,27,33],[],[],[5,34]]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s1 : checkS1 c40b9_pins 4096 4895 c40b9_rows1 c40b9_cols1 c40b9_forbMs c40b9_domMs c40b9_bands1 c40b9_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_gap1 : (decide (sumI c40b9_rows1 + sumI c40b9_cols1 + sumElem (fun b => b.mX + b.mY) c40b9_bands1 - 4096 * (4 * (298864 + 1)) ≤ 4895)) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_dm : checkDomMasks c40b9_domL c40b9_domMs = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_domL : c40b9_domL.length = 81 := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2_nb : checkS2NoBands c40b9_pins 1 c40b9_rows2 c40b9_cols2 c40b9_domL c40b9_bands2 c40b9_menus2 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2_b0 : (c40b9_bands2.take 15).all (fun b => b.verify c40b9_pins c40b9_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2_b1 : ((c40b9_bands2.drop 15).take 12).all (fun b => b.verify c40b9_pins c40b9_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2_b2 : (((c40b9_bands2.drop 15).drop 12).take 2).all (fun b => b.verify c40b9_pins c40b9_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2_b3 : ((((c40b9_bands2.drop 15).drop 12).drop 2).take 2).all (fun b => b.verify c40b9_pins c40b9_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2_b4 : (((((c40b9_bands2.drop 15).drop 12).drop 2).drop 2).take 2).all (fun b => b.verify c40b9_pins c40b9_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2_b5 : (((((c40b9_bands2.drop 15).drop 12).drop 2).drop 2).drop 2).all (fun b => b.verify c40b9_pins c40b9_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_s2 : checkS2 c40b9_pins 1 c40b9_rows2 c40b9_cols2 c40b9_domL c40b9_bands2 c40b9_menus2 = true :=
  checkS2_of_parts c40b9_ok_s2_nb (list_all_of_take_drop 15 _ c40b9_ok_s2_b0 (list_all_of_take_drop 12 _ c40b9_ok_s2_b1 (list_all_of_take_drop 2 _ c40b9_ok_s2_b2 (list_all_of_take_drop 2 _ c40b9_ok_s2_b3 (list_all_of_take_drop 2 _ c40b9_ok_s2_b4 c40b9_ok_s2_b5)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c40b9_ok_tot2 : (decide (sumI c40b9_rows2 + sumI c40b9_cols2 + sumElem BandAny.margin c40b9_bands2 < 1 * (4 * (298864 + 1)))) = true := by rfl

private theorem c40b9_kill (q : Bij81) (ob : ObeysPins c40b9_pins q.f)
    (hforb : ∀ i,i < 81 → (nthD c40b9_forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (298864 + 1) :=
  kill_by_S1S2 c40b9_ok_s1 (of_decide_eq_true c40b9_ok_gap1) c40b9_ok_dm c40b9_ok_domL c40b9_ok_s2
    (of_decide_eq_true c40b9_ok_tot2) (by decide) (by decide) q ob hforb

private def k178_pins : List (Nat × Nat) := [(29,78),(35,1),(39,63),(59,0),(71,80),(79,8)]
private def k178_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def k178_rows1 : List Int := [21185,21825,22057,22693,22257,24133,22297,24133,23653,24833,18345,27281,18582,24399,25915,26076,17698,28485,18541,29249,25653,24517,17990,30087,23482,25029,26116,28555,16753,28240,17209,27888,25893,24371,27025,36700,18413,25226,25858,36100,21185,30775,21185,26804,29043,21763,21185,30809,22297,28251,22894,27337,21185,29963,24326,30140,23662,21083,21185,57472,21185,21451,28883,28031,24458,30970,21185,26753,23107,31347,21185,55168,21185,22555,29335,27710,24433,31408,21185,51328,26041]
private def k178_cols1 : List Int := [0,0,-6456,-9741,-10718,-9741,-6357,78,0,3,-8578,-13549,-16093,-16849,-16093,-13537,-8575,6,-6436,-13549,-17541,-19357,-19889,-19357,-17541,-13549,-6391,-9741,-16093,-19357,-20537,-20861,-20537,-19357,-16093,-9741,-10734,-16849,-19889,-20861,-21185,-20861,-19889,-16849,-10689,-9741,-16093,-19357,-20537,-20861,-20537,-19357,-16093,-9741,-6430,-13549,-17541,-19357,-19889,-19357,-17541,-13549,-6385,0,-8572,-13549,-16093,-16849,-16093,-13549,-8569,12,10009,9,-6452,-9741,-10705,-9741,0,0,0]
set_option maxRecDepth 200000 in
private def k178_bands1 : List Band1 := [⟨11,10,-56,-56,[10,21,32,43,54,65,76],[],[[13,1916,2008,2008,2008,2008,2008,1916,0],[59,151,151,151,151,84,151,151,0],[19,73,67,67,0,73,73,73,25],[266,186,53,266,198,219,0,120,266],[12,124,124,89,124,89,124,124,0],[917,933,832,253,0,253,844,933,933],[13,200,200,141,145,141,200,200,0]],[[45,1932,2024,2024,2024,2024,2024,1932,0],[45,156,156,100,156,100,156,156,0],[32,83,80,83,0,83,83,83,35],[292,203,99,292,243,292,0,188,292],[45,280,280,244,140,244,280,280,0],[880,880,880,267,0,267,775,880,880],[45,200,200,141,161,141,200,200,0]],[[0],[13,1916,2008,2008,2008,2008,2008,1916,0],[72,1975,2067,2159,2159,2159,2159,2159,2159,2159,2159,2159,2159,2159,2067,1916,0],[91,1994,2086,2178,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2232,2184,2092,1941,25],[357,2260,2352,2444,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2450,2358,2207,291],[369,2272,2384,2476,2568,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2622,2574,2482,2358,2207,291],[1286,3189,3301,3393,3485,3539,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3555,3507,3415,3291,3140,1224],[1299,3202,3389,3501,3593,3685,3739,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3755,3707,3615,3491,3340,3140,1224]],[[0],[45,1932,2024,2024,2024,2024,2024,1932,0],[90,1977,2088,2180,2180,2180,2180,2180,2180,2180,2180,2180,2180,2180,2088,1932,0],[122,2009,2120,2212,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2263,2215,2123,1967,35],[414,2301,2412,2504,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2555,2507,2415,2259,327],[459,2346,2581,2692,2784,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2835,2787,2695,2539,2259,327],[1339,3226,3461,3572,3664,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3715,3667,3575,3419,3139,1207],[1384,3271,3506,3661,3772,3864,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3915,3867,3775,3619,3419,3139,1207]],3755,3915⟩,⟨12,4,-32,-30,[11,23,47],[59,71,35],[[276,143,6,176,64,176,0,48,32],[1464,1331,966,355,0,227,704,522,509],[824,680,533,389,256,144,64,16,0]],[[531,323,339,448,353,448,0,320,304],[864,656,449,336,224,144,95,80,0],[864,656,480,336,224,144,96,80,0]],[[0],[276,143,6,176,64,176,0,48,32],[1740,1607,1474,1640,1528,1640,1507,1512,1496,1363,998,880,704,752,736,557,541],[2564,2431,2298,2464,2352,2464,2331,2336,2320,2187,2043,1896,1752,1640,1560,1512,1496,1363,1074,930,800,752,736,557,541]],[[0],[531,323,339,448,353,448,0,320,304],[1395,1187,1203,1312,1217,1312,1104,1184,1168,960,753,640,528,448,400,384,304],[2259,2051,2067,2176,2081,2176,1968,2048,2032,1824,1648,1504,1392,1312,1264,1248,1168,960,784,640,528,480,464,384,304]],1496,1248⟩,⟨13,12,-48,-48,[12,25,38,51,64,77],[],[[12,1860,1919,1899,1899,1899,1919,1860,0],[62,62,62,0,62,42,62,42,22],[385,405,358,315,0,321,358,405,385],[283,67,158,283,202,254,123,0,283],[12,191,191,132,120,132,191,191,0],[1078,1101,957,294,0,294,832,1101,1101]],[[45,1877,1936,1916,1916,1922,1936,1877,0],[79,86,86,0,79,12,86,86,34],[419,474,415,355,0,358,316,474,422],[204,204,99,204,123,204,0,189,204],[45,184,184,125,136,125,184,184,0],[1051,1051,907,307,0,307,775,1051,1051]],[[0],[12,1860,1919,1899,1899,1899,1919,1860,0],[74,1922,1981,1981,1981,1961,1981,1981,1981,1961,1981,1961,1981,1961,1941,1882,22],[459,2307,2366,2386,2386,2386,2366,2386,2386,2386,2386,2386,2366,2386,2386,2386,2366,2386,2366,2386,2366,2346,2326,2267,407],[742,2590,2649,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2669,2649,2669,2649,2669,2649,2629,2609,2550,690],[754,2602,2781,2840,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2860,2840,2820,2800,2741,2550,690],[1832,3680,3859,3918,3941,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3961,3941,3921,3901,3842,3651,1791]],[[0],[45,1877,1936,1916,1916,1922,1936,1877,0],[124,1956,2015,2022,2022,2002,2015,2022,2022,2022,2015,2008,2022,2022,1970,1911,34],[543,2375,2434,2489,2496,2496,2476,2489,2496,2496,2496,2496,2482,2496,2496,2496,2496,2489,2482,2496,2496,2444,2392,2333,456],[747,2579,2638,2693,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2700,2686,2700,2700,2648,2596,2537,660],[792,2624,2763,2822,2877,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2884,2832,2780,2721,2537,660],[1843,3675,3814,3873,3928,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3935,3883,3831,3772,3588,1711]],3961,3935⟩,⟨14,6,-40,-40,[13,27,41,55,69],[],[[12,215,203,144,179,144,203,227,0],[94,82,70,0,46,30,94,80,94],[1022,1088,933,329,0,293,915,1088,1100],[832,783,808,354,0,384,832,807,832],[1893,1965,1472,544,0,550,1472,1965,1977]],[[45,231,219,160,195,160,207,231,0],[72,0,48,13,1,28,60,48,72],[1022,1049,980,372,0,372,848,1005,1061],[883,770,859,344,0,359,871,890,883],[1912,1900,1359,408,0,563,1415,1912,1912]],[[0],[12,215,203,144,179,144,203,227,0],[106,309,297,285,273,261,297,321,309,309,297,273,297,321,307,321,94],[1128,1331,1397,1385,1373,1361,1349,1385,1409,1409,1397,1385,1373,1385,1409,1421,1409,1409,1397,1385,1409,1421,1409,1421,1194],[1960,2163,2229,2217,2205,2193,2181,2217,2241,2241,2229,2217,2205,2217,2241,2253,2241,2241,2229,2217,2241,2253,2241,2253,2241,2241,2241,2253,2241,2253,2241,2253,2026],[3853,4056,4128,4194,4182,4170,4158,4146,4182,4206,4206,4194,4182,4170,4182,4206,4218,4218,4206,4194,4182,4206,4218,4230,4218,4218,4206,4206,4218,4230,4218,4230,4218,4218,4218,4230,4218,4230,4218,4230,4003]],[[0],[45,231,219,160,195,160,207,231,0],[117,303,291,279,267,232,279,303,279,303,291,243,267,291,279,303,72],[1139,1325,1352,1340,1328,1316,1301,1328,1352,1364,1352,1340,1328,1316,1340,1364,1352,1364,1352,1304,1328,1352,1340,1364,1133],[2022,2208,2235,2223,2211,2199,2187,2211,2235,2247,2235,2223,2211,2199,2223,2247,2254,2247,2235,2223,2211,2235,2254,2247,2254,2247,2235,2223,2242,2235,2254,2247,2016],[3934,4120,4147,4135,4123,4111,4099,4123,4147,4159,4147,4135,4123,4111,4135,4159,4166,4159,4147,4135,4123,4147,4166,4166,4166,4159,4147,4135,4154,4166,4166,4166,4166,4159,4147,4154,4154,4166,4166,4159,3928]],4182,4123⟩,⟨15,8,-24,-28,[14,44,74],[59,29],[[82,50,30,7,0,7,30,62,70],[427,269,390,224,0,224,384,263,423],[362,291,325,167,0,167,319,282,359]],[[116,32,34,8,17,8,0,32,71],[443,362,426,199,0,199,327,359,398],[379,298,362,143,0,143,263,295,334]],[[0],[82,50,30,7,0,7,30,62,70],[509,477,472,440,427,434,466,489,505,473,460,430,423,446,454,485,493],[871,839,834,802,797,796,828,851,868,836,831,799,786,808,825,848,864,832,819,789,782,805,813,844,852]],[[0],[116,32,34,8,17,8,0,32,71],[559,478,542,458,460,451,443,475,514,458,497,406,415,406,398,430,469],[938,857,921,840,904,830,822,854,893,837,876,820,859,785,777,809,848,792,831,740,749,740,732,764,803]],786,777⟩,⟨16,8,-40,-24,[15,31,47,63],[79],[[44,0,6,21,6,21,6,0,32],[168,136,131,162,0,162,130,124,156],[2221,2219,1457,449,0,438,1408,2173,2297],[44,12,6,38,6,38,6,0,32]],[[77,0,6,22,23,22,6,0,32],[201,146,106,179,0,179,115,124,156],[2166,1882,1514,483,0,419,1287,2089,2003],[77,45,55,55,23,55,23,0,32]],[[0],[44,0,6,21,6,21,6,0,32],[212,180,175,206,174,206,183,168,200,168,183,194,162,194,162,156,188],[2433,2431,2399,2427,2425,2427,2425,2402,2509,2477,2472,2503,2471,2503,2480,2465,2497,2465,2480,2491,2459,2491,2459,2453,2485],[2477,2475,2443,2471,2469,2471,2469,2463,2553,2521,2516,2547,2515,2547,2541,2510,2541,2518,2541,2535,2503,2535,2529,2518,2529,2497,2529,2523,2491,2523,2491,2485,2517]],[[0],[77,0,6,22,23,22,6,0,32],[278,223,207,256,224,256,207,202,233,202,201,211,179,211,162,156,188],[2444,2389,2373,2422,2390,2422,2373,2368,2399,2368,2367,2377,2345,2377,2328,2322,2354,2290,2300,2268,2300,2251,2245,2277,2191],[2521,2489,2499,2499,2467,2499,2477,2477,2477,2445,2477,2454,2423,2454,2432,2432,2432,2400,2432,2409,2377,2409,2377,2355,2386,2355,2332,2300,2332,2300,2277,2309,2223]],2503,2423⟩,⟨17,16,-32,-32,[16,33,50,67],[],[[12,2084,2271,2271,2271,2271,2271,2084,0],[12,103,103,103,103,103,103,103,0],[12,572,572,572,532,572,572,572,0],[102,102,38,102,102,102,0,96,102]],[[45,2100,2288,2288,2288,2288,2288,2100,0],[45,167,167,167,167,167,167,167,0],[45,588,444,588,548,588,444,588,0],[175,99,111,175,111,175,0,96,175]],[[0],[12,2084,2271,2271,2271,2271,2271,2084,0],[24,2096,2283,2374,2374,2374,2374,2374,2374,2374,2374,2374,2374,2374,2271,2084,0],[36,2108,2668,2855,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2946,2843,2656,2084,0],[138,2210,2770,2957,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,3048,2945,2758,2186,102]],[[0],[45,2100,2288,2288,2288,2288,2288,2100,0],[90,2145,2333,2455,2455,2455,2455,2455,2455,2455,2455,2455,2455,2455,2288,2100,0],[135,2190,2733,2921,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,3043,2876,2688,2100,0],[310,2365,2908,3096,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3218,3051,2863,2275,175]],3048,3218⟩,⟨18,6,-16,-14,[17,53],[71,35],[[89,99,165,125,0,231,159,93,89],[828,782,710,686,710,0,704,776,828]],[[106,82,202,139,0,139,103,79,103],[1148,1112,1002,350,0,350,1049,1121,1145]],[[0],[89,99,165,125,0,231,159,93,89],[917,927,993,953,907,1059,1013,941,917,941,993,953,1007,1059,987,921,917]],[[0],[106,82,202,139,0,139,103,79,103],[1254,1230,1350,1314,1251,1287,1251,1227,1251,1323,1347,1284,1260,1284,1248,1224,1248]],917,1227⟩,⟨19,18,-32,-32,[18,37,56,75],[],[[12,1860,1940,1920,1940,1920,1940,1860,0],[15,0,15,0,15,0,15,0,15],[12,348,287,348,276,348,287,348,0],[35,20,15,20,0,20,9,14,35]],[[45,1877,1957,1936,1957,1936,1957,1877,0],[15,0,15,0,15,0,15,0,15],[45,364,304,364,292,364,304,364,0],[87,72,87,72,19,72,0,69,87]],[[0],[12,1860,1940,1920,1940,1920,1940,1860,0],[27,1875,1955,1940,1955,1940,1955,1940,1955,1940,1955,1940,1955,1940,1955,1875,15],[39,1887,2223,2303,2288,2303,2288,2303,2288,2303,2288,2303,2288,2303,2288,2303,2288,2303,2288,2303,2288,2303,2223,1875,15],[74,1922,2258,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2323,2338,2258,1910,50]],[[0],[45,1877,1957,1936,1957,1936,1957,1877,0],[60,1892,1972,1957,1972,1957,1972,1957,1972,1957,1972,1957,1972,1957,1972,1892,15],[105,1937,2256,2336,2321,2336,2321,2336,2321,2336,2321,2336,2321,2336,2321,2336,2321,2336,2321,2336,2321,2336,2256,1892,15],[192,2024,2343,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2408,2423,2343,1979,102]],2323,2408⟩,⟨20,8,-18,-16,[19],[59,79,39],[[2560,2016,1536,1120,768,480,256,96,0]],[[2048,1568,1152,800,512,288,128,32,0]],[[0],[2560,2016,1536,1120,768,480,256,96,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],-32,0⟩,⟨21,12,-24,-24,[20,41,62],[],[[217,150,84,0,0,0,84,156,204],[217,163,96,12,0,48,109,157,217],[460,282,358,216,0,216,352,276,460]],[[250,137,100,0,17,0,69,137,205],[250,151,103,0,17,0,136,204,208],[476,366,393,186,0,186,295,363,431]],[[0],[217,150,84,0,0,0,84,156,204],[434,380,313,247,217,265,326,374,434,367,301,217,217,265,313,373,421],[894,840,792,738,677,725,786,834,894,840,792,725,678,726,786,834,894,827,779,677,677,725,773,833,881]],[[0],[250,137,100,0,17,0,69,137,205],[500,401,353,251,267,250,386,454,458,356,308,221,225,273,341,409,413],[976,877,893,794,746,726,862,930,934,847,851,749,701,749,817,885,889,802,806,652,656,704,772,840,844]],678,701⟩,⟨22,10,-24,-24,[21,43,65],[],[[130,147,107,0,38,67,107,159,177],[110,80,40,0,18,48,88,140,110],[170,200,160,40,0,40,148,200,229]],[[127,110,70,18,0,18,58,110,127],[127,97,57,17,0,17,57,109,127],[230,200,160,40,0,40,160,212,230]],[[0],[130,147,107,0,38,67,107,159,177],[240,257,227,187,148,178,218,270,287,257,217,178,207,247,299,317,287],[410,440,457,427,387,348,388,440,470,487,457,417,378,418,470,499,517,487,447,407,447,499,528,546,516]],[[0],[127,110,70,18,0,18,58,110,127],[254,237,207,167,127,145,185,237,254,237,197,145,127,167,219,237,254],[484,467,437,407,367,375,415,467,484,467,437,397,357,397,449,467,484,467,427,375,379,431,449,467,484]],378,357⟩,⟨23,22,-24,-24,[22,45,68],[],[[13,2028,2149,2163,2107,2163,2149,2028,0],[12,908,873,887,895,887,873,908,0],[12,516,423,495,447,495,481,516,0]],[[46,2045,2144,2158,2123,2158,2144,2045,0],[45,924,890,903,911,903,890,924,0],[45,533,445,511,463,511,445,533,0]],[[0],[13,2028,2149,2163,2107,2163,2149,2028,0],[25,2040,2936,3057,3071,3036,3071,3058,3050,3058,3071,3036,3071,3057,2936,2028,0],[37,2052,2948,3452,3573,3587,3552,3587,3574,3566,3574,3587,3553,3587,3574,3566,3574,3587,3552,3587,3573,3452,2936,2028,0]],[[0],[46,2045,2144,2158,2123,2158,2144,2045,0],[91,2090,2969,3068,3082,3048,3082,3069,3061,3069,3082,3048,3082,3068,2969,2045,0],[136,2135,3014,3502,3601,3615,3581,3615,3602,3594,3602,3615,3581,3615,3602,3594,3602,3615,3581,3615,3601,3502,2969,2045,0]],3553,3581⟩,⟨24,8,-8,-8,[23,47],[71],[[0,224,448,416,448,544,704,864,1088],[0,160,128,160,256,416,640,864,1088]],[[392,552,776,227,0,419,1032,1192,1416],[0,160,128,160,256,416,640,800,1024]],[[0],[0,224,448,416,448,544,704,864,1088],[0,224,448,608,576,608,704,864,1088,1312,1536,1504,1536,1632,1792,1952,2176]],[[0],[392,552,776,227,0,419,1032,1192,1416],[392,552,776,936,904,936,1032,1192,1416,1576,1800,1576,1672,1832,2056,2216,2440]],576,904⟩,⟨25,20,-24,-24,[24,49,74],[],[[12,404,324,394,327,391,324,404,0],[195,128,134,115,0,115,128,121,195],[157,90,160,80,0,80,160,93,157]],[[45,421,341,408,344,408,341,421,0],[211,144,170,131,0,131,71,141,211],[157,93,160,80,0,80,160,93,157]],[[0],[12,404,324,394,327,391,324,404,0],[207,599,532,589,522,586,519,599,532,599,519,589,522,586,525,599,195],[364,756,689,759,692,749,682,759,692,759,692,759,679,759,692,759,692,759,682,746,685,759,692,756,352]],[[0],[45,421,341,408,344,408,341,421,0],[256,632,565,619,555,619,552,632,565,632,552,619,555,619,562,632,211],[413,789,725,792,725,779,715,792,725,792,725,792,712,792,725,792,725,792,715,779,722,792,725,789,368]],679,712⟩,⟨26,12,-24,-24,[25,51,77],[],[[204,202,91,43,12,0,91,235,233],[192,162,50,2,0,30,78,222,192],[306,336,74,48,0,48,192,336,367]],[[208,190,78,30,0,18,66,190,208],[208,178,66,18,0,18,66,190,208],[334,304,160,48,0,48,192,316,334]],[[0],[204,202,91,43,12,0,91,235,233],[396,394,364,253,205,234,283,427,425,395,283,235,265,313,457,455,425],[702,732,730,700,589,541,589,733,763,761,731,620,572,619,763,794,792,762,650,602,649,793,824,822,792]],[[0],[208,190,78,30,0,18,66,190,208],[416,398,368,256,208,226,274,398,416,398,286,238,208,256,380,398,416],[750,732,702,672,560,560,608,732,750,732,702,590,542,590,714,732,750,732,620,572,572,696,714,732,750]],572,542⟩,⟨27,18,-24,-24,[26,53,80],[],[[149,0,21,0,21,0,21,0,149],[1157,1178,1029,365,0,1051,1029,1178,1157],[224,203,0,75,96,75,0,72,224]],[[149,64,69,0,5,0,72,67,149],[226,231,146,87,82,87,0,231,226],[149,144,72,0,5,0,72,144,149]],[[0],[149,0,21,0,21,0,21,0,149],[1306,1327,1178,1199,1178,1200,1178,1327,1306,1327,1178,1199,1178,1200,1178,1327,1306],[1530,1551,1530,1423,1402,1424,1403,1551,1530,1551,1530,1423,1402,1424,1403,1551,1530,1551,1402,1423,1402,1424,1402,1551,1530]],[[0],[149,64,69,0,5,0,72,67,149],[375,380,295,300,231,236,298,380,375,380,295,236,231,303,298,380,375],[524,529,524,452,444,385,447,529,524,529,524,452,380,452,524,529,524,529,447,385,447,452,524,529,524]],1402,380⟩,⟨28,12,-16,-16,[27,55],[],[[32,80,174,222,0,192,144,76,28],[194,126,78,30,48,0,48,96,190]],[[45,93,207,159,20,144,96,48,0],[207,159,111,63,96,48,0,48,162]],[[0],[32,80,174,222,0,192,144,76,28],[226,274,368,416,348,386,338,270,222,270,364,412,288,382,334,266,218]],[[0],[45,93,207,159,20,144,96,48,0],[252,300,414,366,318,351,303,255,207,255,369,321,192,306,258,210,162]],222,207⟩,⟨29,28,-16,-16,[28,57],[],[[13,2496,2608,2720,2704,2720,2608,2308,0],[12,1188,1076,964,980,964,1076,1188,0]],[[2624,2324,2624,2736,2720,2736,2624,2512,0],[0,1159,1047,935,951,935,1047,1159,1047]],[[0],[13,2496,2608,2720,2704,2720,2608,2308,0],[25,2508,3684,3796,3908,3892,3908,3796,3684,3796,3908,3892,3908,3796,3496,2308,0]],[[0],[2624,2324,2624,2736,2720,2736,2624,2512,0],[2624,3783,3671,3783,3895,3879,3895,3783,3671,3783,3895,3879,3895,3783,3671,3559,1047]],3684,3671⟩,⟨30,8,0,-4,[],[59,29],[],[],[[0]],[[0]],0,(-128)⟩,⟨31,30,-16,-16,[30,61],[],[[13,2196,2416,2536,2504,2536,2416,2196,0],[12,1076,956,836,868,836,956,1076,0]],[[2432,2312,2432,2552,2520,2552,2432,2312,0],[0,1047,927,807,839,807,927,1047,927]],[[0],[13,2196,2416,2536,2504,2536,2416,2196,0],[25,2208,3272,3492,3612,3580,3612,3492,3372,3492,3612,3580,3612,3492,3272,2196,0]],[[0],[2432,2312,2432,2552,2520,2552,2432,2312,0],[2432,3479,3359,3479,3599,3567,3599,3479,3359,3479,3599,3567,3599,3479,3359,3239,927]],3372,3359⟩,⟨32,16,-16,-16,[31,63],[],[[7,0,57,54,118,54,51,6,19],[99,112,67,64,0,64,61,118,111]],[[0,64,128,64,128,64,19,83,45],[95,57,121,76,12,76,0,76,140]],[[0],[7,0,57,54,118,54,51,6,19],[106,119,156,169,217,230,185,182,118,182,179,236,229,169,162,137,130]],[[0],[0,64,128,64,128,64,19,83,45],[95,159,223,185,249,204,249,204,140,204,268,204,268,204,159,223,185]],118,140⟩,⟨33,20,-16,-16,[32,65],[],[[6,86,166,406,486,400,160,80,0],[486,406,166,80,0,80,160,400,480]],[[3,83,163,400,480,400,160,80,0],[480,400,153,80,0,80,160,397,477]],[[0],[6,86,166,406,486,400,160,80,0],[492,572,652,892,972,892,806,566,486,566,806,886,966,880,640,560,480]],[[0],[3,83,163,400,480,400,160,80,0],[483,563,643,880,960,880,800,560,480,560,797,877,957,877,637,557,477]],486,480⟩,⟨34,16,-16,-16,[33,67],[],[[0,64,128,69,103,69,128,64,0],[128,64,0,59,25,59,0,64,128]],[[0,64,128,69,56,69,128,64,0],[128,64,0,59,72,59,0,64,128]],[[0],[0,64,128,69,103,69,128,64,0],[128,192,256,197,231,197,256,192,128,192,256,197,231,197,256,192,128]],[[0],[0,64,128,69,56,69,128,64,0],[128,192,256,197,184,197,256,192,128,192,256,197,184,197,256,192,128]],128,128⟩,⟨35,24,-16,-16,[34,69],[],[[0,102,198,486,283,480,192,96,0],[486,390,102,6,96,0,96,384,480]],[[3,99,195,483,269,328,52,96,0],[483,387,251,155,96,0,96,384,480]],[[0],[0,102,198,486,283,480,192,96,0],[486,588,684,972,876,966,870,582,486,582,870,966,864,960,672,576,480]],[[0],[3,99,195,483,269,328,52,96,0],[486,582,678,966,870,811,715,579,483,579,867,963,749,808,532,576,480]],486,483⟩,⟨36,12,0,2,[],[71,35],[],[],[[0]],[[0]],0,(-48)⟩,⟨37,36,-16,-16,[36,73],[],[[13,1860,2004,2052,2068,2052,2004,1860,0],[12,740,596,548,532,548,596,740,0]],[[2020,1876,2020,2000,2084,2068,2020,1876,0],[0,711,567,519,503,587,567,711,567]],[[0],[13,1860,2004,2052,2068,2052,2004,1860,0],[25,1872,2600,2744,2792,2808,2792,2744,2600,2744,2792,2808,2792,2744,2600,1860,0]],[[0],[2020,1876,2020,2000,2084,2068,2020,1876,0],[2020,2731,2587,2731,2711,2795,2779,2731,2587,2731,2711,2795,2779,2731,2587,2443,567]],2600,2587⟩,⟨38,18,-16,-16,[37,75],[],[[0,72,144,72,135,72,144,72,0],[144,72,0,72,9,72,0,72,144]],[[0,72,144,72,118,72,144,72,0],[144,72,0,72,26,72,0,72,144]],[[0],[0,72,144,72,135,72,144,72,0],[144,216,288,216,279,216,288,216,144,216,288,216,279,216,288,216,144]],[[0],[0,72,144,72,118,72,144,72,0],[144,216,288,216,262,216,288,216,144,216,288,216,262,216,288,216,144]],144,144⟩,⟨39,24,-16,-16,[38,77],[],[[6,102,198,486,774,480,192,96,0],[774,678,384,96,0,96,384,672,768]],[[3,99,195,483,789,480,192,96,0],[789,693,384,96,0,96,384,690,786]],[[0],[6,102,198,486,774,480,192,96,0],[780,876,972,1260,1548,1452,1158,870,774,870,1158,1446,1542,1248,960,864,768]],[[0],[3,99,195,483,789,480,192,96,0],[792,888,984,1272,1578,1482,1173,885,789,885,1173,1479,1575,1266,978,882,786]],774,789⟩,⟨40,16,-2,0,[],[79,39],[],[],[[0]],[[0]],-64,0⟩]
set_option maxRecDepth 200000 in
private def k178_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],[(0,1),(11,0)],[(12,0)],[(1,1),(13,0)],[(14,0)],[(2,1),(15,0)],[(16,0)],[(3,1),(17,0)],[(18,0)],[],[(20,0)],[(5,1),(21,0)],[(0,2),(22,0)],[(6,1),(23,0)],[(24,0)],[],[(26,0)],[(8,1),(27,0)],[(2,2),(28,0)],[],[],[(3,2),(10,1)],[],[(0,3),(11,1)],[(4,1)],[(12,1)],[],[(1,2),(5,2),(13,1)],[],[(14,1)],[(6,2)],[(2,3),(15,1)],[],[(7,1),(16,1)],[(0,4)],[(3,3),(17,1)],[(8,2)],[(18,1)],[],[],[],[(20,1)],[(10,2)],[(5,3),(21,1)],[(2,4)],[(0,5),(11,2),(22,1)],[],[(6,3),(23,1)],[(12,2)],[(3,4),(24,1)],[],[],[],[(26,1)],[(4,2),(14,2)],[(8,3),(27,1)],[(0,6)],[(2,5),(15,2),(28,1)],[],[],[(16,2)]]
private def k178_domMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k178_ok_s1 : checkS1 k178_pins 1 (-1) k178_rows1 k178_cols1 k178_forbMs k178_domMs k178_bands1 k178_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k178_ok_tot : (decide (sumI k178_rows1 + sumI k178_cols1 + sumElem (fun b => b.mX + b.mY) k178_bands1 < 1 * (4 * (298864 + 1)))) = true := by rfl

private theorem k178_kill (q : Bij81) (ob : ObeysPins k178_pins q.f)
    (hforb : ∀ i,i < 81 → (nthD k178_forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (298864 + 1) :=
  kill_by_S1 k178_ok_s1 (of_decide_eq_true k178_ok_tot) (by decide) q ob hforb

private def k978_pins : List (Nat × Nat) := [(29,78),(35,9),(39,63),(59,0),(71,80),(79,8)]
private def k978_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def k978_rows1 : List Int := [86597002,89218442,90168714,92790154,90987914,98558922,91151754,94383182,89638295,100155842,75006280,111596438,75937044,99902331,106084771,106135192,72352072,115796223,75856283,103395828,105076328,100586029,73553566,121568766,96006459,102106973,105925325,116882638,68485448,115671040,70353224,114035567,105916642,99378623,110511585,150323200,75268424,102984736,105771601,147865600,86597002,125851988,86597002,110009840,118852051,88987294,86597002,125921512,91151754,115029453,93618504,112308974,86597002,125510579,99483977,123270674,96758666,86077543,86597002,235405312,86597002,87584871,118369990,114782526,99986071,126427221,86597002,109618363,94492317,128360237,86597002,225968128,86597002,92106855,120044046,113582072,99883249,128619936,86597002,210239488,106209106]
private def k978_cols1 : List Int := [0,156381,-26303552,-39729801,-43797475,-39747773,-26196602,259355,0,0,-34921376,-55287178,-65745676,-68853130,-65756554,-55287178,-34915809,196730,-26335829,-55313889,-71687562,-79109514,-81288586,-79109514,-71687562,-55313889,-26086816,-39763789,-65730607,-79109514,-83942794,-85269898,-83942794,-79109514,-65756554,-39493021,-43719182,-68853130,-81288586,-85269898,-86597002,-85269898,-81288586,-68853130,-43581965,-39747773,-65756554,-79109514,-83942794,-85269898,-83942794,-79109514,-65740537,-39461171,-26287140,-55313889,-71687562,-79109514,-81288586,-79109514,-71687562,-55313889,-26016371,0,-34993886,-55313889,-65756554,-68853130,-65756554,-55313889,-34988319,-30646,41066042,-102974,-26109820,-39740678,-43736260,-39758650,0,0,0]
set_option maxRecDepth 200000 in
private def k978_bands1 : List Band1 := [⟨6,8192,-70,-76,[5,11,17,23,41,47,53,65,77],[59,71,35,29],[[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984]],[[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256]],[[0],[0,23998,47996,71994,95992,119990,143988,167986,191984],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968,407966,431964,455962,479960,503958,527956,551954,575952],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968,407966,431964,455962,479960,503958,527956,551954,575952,599950,623948,647946,671944,695942,719940,743938,767936],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968,407966,431964,455962,479960,503958,527956,551954,575952,599950,623948,647946,671944,695942,719940,743938,767936,791934,815932,839930,863928,887926,911924,935922,959920],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968,407966,431964,455962,479960,503958,527956,551954,575952,599950,623948,647946,671944,695942,719940,743938,767936,791934,815932,839930,863928,887926,911924,935922,959920,983918,1007916,1031914,1055912,1079910,1103908,1127906,1151904],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968,407966,431964,455962,479960,503958,527956,551954,575952,599950,623948,647946,671944,695942,719940,743938,767936,791934,815932,839930,863928,887926,911924,935922,959920,983918,1007916,1031914,1055912,1079910,1103908,1127906,1151904,1175902,1199900,1223898,1247896,1271894,1295892,1319890,1343888],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968,407966,431964,455962,479960,503958,527956,551954,575952,599950,623948,647946,671944,695942,719940,743938,767936,791934,815932,839930,863928,887926,911924,935922,959920,983918,1007916,1031914,1055912,1079910,1103908,1127906,1151904,1175902,1199900,1223898,1247896,1271894,1295892,1319890,1343888,1367886,1391884,1415882,1439880,1463878,1487876,1511874,1535872],[0,23998,47996,71994,95992,119990,143988,167986,191984,215982,239980,263978,287976,311974,335972,359970,383968,407966,431964,455962,479960,503958,527956,551954,575952,599950,623948,647946,671944,695942,719940,743938,767936,791934,815932,839930,863928,887926,911924,935922,959920,983918,1007916,1031914,1055912,1079910,1103908,1127906,1151904,1175902,1199900,1223898,1247896,1271894,1295892,1319890,1343888,1367886,1391884,1415882,1439880,1463878,1487876,1511874,1535872,1559870,1583868,1607866,1631864,1655862,1679860,1703858,1727856]],[[0],[0,31532,63064,94596,126128,157660,189192,220724,252256],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512,536044,567576,599108,630640,662172,693704,725236,756768],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512,536044,567576,599108,630640,662172,693704,725236,756768,788300,819832,851364,882896,914428,945960,977492,1009024],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512,536044,567576,599108,630640,662172,693704,725236,756768,788300,819832,851364,882896,914428,945960,977492,1009024,1040556,1072088,1103620,1135152,1166684,1198216,1229748,1261280],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512,536044,567576,599108,630640,662172,693704,725236,756768,788300,819832,851364,882896,914428,945960,977492,1009024,1040556,1072088,1103620,1135152,1166684,1198216,1229748,1261280,1292812,1324344,1355876,1387408,1418940,1450472,1482004,1513536],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512,536044,567576,599108,630640,662172,693704,725236,756768,788300,819832,851364,882896,914428,945960,977492,1009024,1040556,1072088,1103620,1135152,1166684,1198216,1229748,1261280,1292812,1324344,1355876,1387408,1418940,1450472,1482004,1513536,1545068,1576600,1608132,1639664,1671196,1702728,1734260,1765792],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512,536044,567576,599108,630640,662172,693704,725236,756768,788300,819832,851364,882896,914428,945960,977492,1009024,1040556,1072088,1103620,1135152,1166684,1198216,1229748,1261280,1292812,1324344,1355876,1387408,1418940,1450472,1482004,1513536,1545068,1576600,1608132,1639664,1671196,1702728,1734260,1765792,1797324,1828856,1860388,1891920,1923452,1954984,1986516,2018048],[0,31532,63064,94596,126128,157660,189192,220724,252256,283788,315320,346852,378384,409916,441448,472980,504512,536044,567576,599108,630640,662172,693704,725236,756768,788300,819832,851364,882896,914428,945960,977492,1009024,1040556,1072088,1103620,1135152,1166684,1198216,1229748,1261280,1292812,1324344,1355876,1387408,1418940,1450472,1482004,1513536,1545068,1576600,1608132,1639664,1671196,1702728,1734260,1765792,1797324,1828856,1860388,1891920,1923452,1954984,1986516,2018048,2049580,2081112,2112644,2144176,2175708,2207240,2238772,2270304]],839930,1198216⟩,⟨8,16384,-50,-48,[7,15,23,31,47,55,63],[71,79,39],[[61214,2064581,1850601,2060389,1889728,2086336,1944223,2075458,0],[213980,0,209788,97814,235735,93622,231543,131435,257489],[3366015,2367156,2997286,1393405,0,1149268,3376892,3246646,3023607],[415299,398134,411107,424080,0,434957,432861,445835,458808],[9329938,8698286,5747570,1655550,0,1853681,6080955,9312102,9639782],[3700649,3554693,3726595,1278459,0,1328911,3748350,3746254,3744158],[45877,28712,41685,54659,0,65536,63440,76413,89386]],[[137217,2218877,1799251,2229754,2044023,2240631,1799251,2244823,0],[213163,0,224040,174619,234917,185497,224040,180725,256672],[3480444,2753221,3081910,1026515,0,1252451,3513076,3518514,3517268],[484293,411065,476456,500609,0,511486,516924,443697,527802],[9383680,8561099,5703350,1628626,0,1928602,6212775,9350775,9356214],[3376389,3381828,3387267,1450310,0,1390835,3409021,3414459,3419898],[38344,43782,49221,54659,0,65536,70975,76414,81852]],[[0],[61214,2064581,1850601,2060389,1889728,2086336,1944223,2075458,0],[275194,2278561,2064581,2274369,2162395,2300316,2158203,2296124,2196016,2322071,2191824,2317879,2217771,2343825,2206893,2332947,257489],[3641209,5644576,5430596,5640384,5528410,5666331,5524218,5662139,5562031,5688086,5557839,5683894,5583786,5709840,5572908,5698963,5568717,5694771,5594663,5720717,5590471,5709839,5579593,5356554,3281096],[4056508,6059875,6042710,6055683,6068656,6081630,6079533,6077438,6090411,6103385,6101288,6099193,6112166,6125139,6123043,6120947,6133921,6146894,6144797,6142702,6155675,6168648,6144798,6157771,6155674,6153579,6166552,6179525,6155674,6168647,6038401,5815362,3739904],[13386446,15389813,15372648,15385621,15398594,15411568,15409471,15407376,15420349,15699657,15682492,15695465,15708438,15721412,15719315,15717220,15730193,15743167,15741070,15738975,15751948,15764921,15762825,15760729,15773703,15786676,15784579,15782484,15795457,15808430,15784580,15797553,15795456,15793361,15806334,15819307,15795456,15808429,15678183,15455144,13379686],[17087095,19090462,19073297,19116408,19099243,19112217,19125189,19138163,19136067,19400306,19383141,19426252,19409087,19422061,19435033,19448007,19445911,19443816,19456788,19469762,19467666,19465570,19478543,19491517,19489421,19487325,19500298,19513271,19511175,19509079,19522053,19535026,19532930,19530834,19543807,19556780,19554684,19552588,19543807,19541711,19554684,19567657,19565561,19563465,19554683,19552587,19422341,19199302,17123844],[17132972,19136339,19119174,19162285,19145121,19158094,19171067,19184040,19181944,19446183,19429018,19472129,19454965,19467938,19480911,19493884,19491788,19489693,19502666,19515639,19513543,19511447,19524421,19537394,19535298,19533202,19546176,19559148,19557053,19554957,19567930,19580903,19578807,19576712,19589685,19602657,19600562,19598466,19611439,19624412,19622316,19620220,19633193,19646166,19644070,19641974,19633193,19631097,19644070,19657043,19654947,19652851,19644069,19641973,19511727,19288688,17213230]],[[0],[137217,2218877,1799251,2229754,2044023,2240631,1799251,2244823,0],[350380,2432040,2218877,2442917,2393496,2453794,2404374,2464671,2415251,2475549,2426128,2486426,2430320,2497303,2425548,2501495,256672],[3830824,5912484,5699321,5923361,5873940,5934238,5884818,5945116,5950554,5955993,5961431,5966870,5972308,5977747,5983185,5988625,5994063,5999502,6004940,6010379,6015817,6014571,6020009,6018763,3773940],[4315117,6396777,6323549,6407654,6413093,6418531,6423970,6429409,6434847,6440286,6445725,6451163,6456602,6462040,6467479,6472918,6478356,6483795,6489234,6494672,6500111,6505549,6510988,6516427,6521865,6527304,6532742,6538181,6543619,6542373,6547811,6546565,4301742],[13698797,15780457,15707229,15791334,15796773,15802211,15807650,15813089,15818527,15823966,15829405,15834843,15840282,15845720,15851159,15856598,15862036,15867475,15872914,15878352,15883791,15889229,15894668,15900107,15905545,15910984,15916422,15921861,15927299,15926053,15931491,15930245,15878079,15883518,15888956,15894395,15899833,15898587,15904025,15902779,13657956],[17075186,19156846,19162285,19167724,19173162,19178601,19184040,19189478,19194917,19200356,19205794,19211233,19216672,19222110,19227549,19232987,19238426,19243865,19249303,19254742,19260181,19265619,19271058,19276496,19281935,19287374,19292812,19298251,19303689,19309128,19314566,19320005,19325443,19330882,19336320,19341759,19347197,19345951,19351389,19350143,19297977,19303416,19308854,19314293,19319731,19318485,19323923,19322677,17077854],[17113530,19195190,19200629,19206068,19211506,19216945,19222384,19227822,19233261,19238700,19244138,19249577,19255016,19260454,19265893,19271331,19276770,19282209,19287647,19293086,19298525,19303963,19309402,19314840,19320279,19325718,19331156,19336595,19342033,19347472,19352910,19358349,19363788,19369226,19374665,19380103,19385542,19390980,19396419,19401857,19407296,19412734,19418173,19423611,19429049,19427803,19433241,19431995,19379830,19385268,19390707,19396145,19401583,19400337,19405775,19404529,17159706]],19533202,19320279⟩,⟨9,24576,-54,-56,[8,17,26,44,53,62,80],[71,35],[[61214,3440837,3310627,3488887,3488887,3472870,3310627,3440837,0],[454816,108154,276557,276557,260540,260540,358717,104699,0],[461274,259155,50901,413225,397208,381192,0,234965,333142],[1535168,814988,1503134,580496,0,629238,1439068,1021814,1407035],[4442256,4426240,3956474,1219662,0,1532849,4022618,4330140,4314124],[1173250,921713,1141217,503946,0,487930,1077151,978847,1045118],[494904,24190,98951,446855,430838,414822,48050,0,366772]],[[137217,3611149,3511248,3643182,3643182,3643182,3511248,3595133,0],[345556,127255,297507,25636,165573,117523,201407,69473,0],[618952,331830,0,522853,522853,474803,107904,342869,426754],[1540587,1112122,1551184,817601,0,874595,1455085,1323151,1407035],[4397682,4529616,4071872,1395324,0,1421190,3812886,4385467,4385467],[1156915,272790,1108866,633100,0,593526,944371,222457,891430],[301541,0,107138,205442,205442,157393,59089,11039,109343]],[[0],[61214,3440837,3310627,3488887,3488887,3472870,3310627,3440837,0],[516030,3895653,3765443,3943703,3943703,3927686,3765444,3895653,3749427,3847604,3847604,3831587,3701377,3799554,3545536,3440837,0],[977304,4356927,4226717,4404977,4404977,4388960,4356928,4356928,4340911,4324895,4308878,4292861,4276845,4260829,4244812,4228796,4212779,4196762,4180746,4164729,4034519,4132696,3878678,3773979,333142],[2512472,5892095,5761885,5940145,5940145,5924128,5908111,5892096,5876079,5860063,5844046,5828029,5812013,5795997,5779980,5763964,5747947,5731930,5715914,5699897,5683880,5667864,5651847,5635831,5619814,5603797,5587781,5571764,5441554,5539731,5285713,5181014,1740177],[6954728,10334351,10318335,10382401,10382401,10366385,10350368,10334352,10318336,10302319,10286303,10270286,10254269,10238253,10222237,10206220,10190204,10174187,10158170,10142154,10126137,10110121,10094104,10078088,10062071,10046054,10030038,10014021,9998004,9981988,9965971,9949955,9933938,9917921,9901905,9885888,9869871,9853855,9599837,9495138,6054301],[8127978,11507601,11491585,11555651,11555651,11539635,11523618,11507602,11491586,11475569,11459553,11443536,11427520,11411503,11395487,11379470,11363454,11347437,11331421,11315404,11299388,11283371,11267355,11251338,11235322,11219305,11203288,11187272,11171255,11155239,11139222,11123206,11107189,11091172,11075156,11059139,11043122,11027106,11011089,10995073,10979056,10963039,10947023,10931006,10914989,10898973,10644955,10540256,7099419],[8622882,12002505,11986489,12050555,12050555,12034539,12018522,12002506,11986490,11970473,11954457,11938441,11922424,11906408,11890391,11874375,11858358,11842342,11826325,11810309,11794292,11778276,11762259,11746243,11730226,11714210,11698193,11682177,11666160,11650144,11634127,11618110,11602094,11586077,11570061,11554044,11538028,11522011,11505994,11489978,11473961,11457944,11441928,11425911,11409895,11393878,11377861,11361845,11345828,11329811,11313795,11297778,11281761,11265745,11011727,10907028,7466191]],[[0],[137217,3611149,3511248,3643182,3643182,3643182,3511248,3595133,0],[482773,3956705,3856804,3988738,3988738,3988738,3940689,3940689,3808755,3892640,3844589,3844589,3712656,3796540,3664606,3595133,0],[1101725,4575657,4475756,4607690,4607690,4607690,4559641,4559641,4511591,4511592,4463542,4463542,4415493,4415493,4367443,4367443,4319393,4319394,4271343,4271343,4139410,4223294,4091360,4021887,426754],[2642312,6116244,6016343,6148277,6148277,6158874,6158874,6158874,6110825,6110825,6062775,6062776,6014726,6014726,5966677,5966677,5918627,5918627,5870578,5870578,5822528,5822528,5774478,5774479,5726428,5726429,5678378,5678379,5546445,5630329,5498395,5428922,1833789],[7039994,10513926,10645860,10545959,10677893,10677893,10688490,10688490,10688490,10640441,10640441,10592391,10592392,10544342,10544342,10544341,10496293,10496292,10448243,10448243,10400194,10400193,10352144,10352144,10304095,10304094,10256045,10256045,10207995,10207995,10159946,10159946,10111896,10111896,10063846,10063846,10015796,10015796,9883862,9814389,6219256],[8196909,11670841,11802775,11702874,11834808,11834808,11845405,11845405,11845405,11797356,11797356,11749307,11749307,11701257,11701258,11701256,11653208,11653207,11605159,11605158,11557109,11557109,11509060,11509059,11461010,11461010,11412961,11412960,11364911,11364911,11316861,11316861,11268812,11268812,11220762,11220762,11172712,11172712,11124662,11124662,11008217,11008217,10960167,10960167,10907226,10907226,10775292,10705819,7110686],[8498450,11972382,12104316,12004415,12136349,12136349,12146946,12146946,12146946,12098897,12098897,12050848,12050848,12002798,12002799,12002797,11954749,11954748,11906700,11906699,11858650,11858650,11810601,11810600,11762551,11762551,11714502,11714501,11666452,11666452,11618403,11618402,11570353,11570353,11522304,11522303,11474254,11474254,11426205,11426204,11378155,11378155,11330105,11330105,11282055,11282055,11234005,11234005,11117560,11117560,11069510,11069510,11016569,11016569,10884635,10815162,7220029]],11682177,11666452⟩,⟨10,16384,-34,-36,[9,19,49,69],[59,79,29,39],[[61215,612340,573515,350196,311371,350196,573515,639051,0],[0,3660567,4211692,5116906,5912666,7706496,9384128,9345303,9121984],[813684,774860,736035,770199,0,796910,617849,874560,835735],[470865,432041,262144,65536,0,65536,262144,458752,492916]],[[137217,803796,738260,530775,465666,541652,738260,803796,0],[0,666579,3572936,4440659,4880913,6555782,6490246,6952468,6887360],[653746,588210,523102,544239,0,675311,552599,674884,609348],[393216,458752,262144,65536,0,65536,262144,458752,479890]],[[0],[61215,612340,573515,350196,311371,350196,573515,639051,0],[61215,3721782,4272907,5178121,5973881,7767711,9445343,9996468,9957643,9918818,9695499,9734324,9957643,10023179,9984354,9761035,9121984],[874899,4535466,5086591,5991805,6787565,8581395,10259027,10810152,10771328,10732503,10766667,10727842,10793378,10836863,10871028,10832203,10793378,10754553,10820089,10832203,10897739,10858914,10820089,10596770,9957719],[1345764,5006331,5557456,6462670,7258430,9052260,10729892,11281017,11242193,11203369,11237532,11198708,11264243,11307728,11341893,11303069,11264244,11225419,11290954,11303068,11368604,11329780,11363944,11325119,11286294,11278841,11313005,11356491,11390655,11351830,11313005,11089686,10450635]],[[0],[137217,803796,738260,530775,465666,541652,738260,803796,0],[137217,803796,3710153,4577876,5244455,6692999,7359578,7294042,7756264,7691156,7625620,7418135,7494120,7690728,7756264,7691156,6887360],[790963,1457542,4363899,5231622,5898201,7346745,8013324,7947788,8410010,8344902,8279366,8300503,8235395,8431575,8410010,8431148,8366040,8300504,8366039,8431575,8366467,8431148,8366040,8300504,7496708],[1184179,1850758,4757115,5624838,6291417,7739961,8406540,8472076,8803226,8868762,8803654,8738118,8759255,8824791,8890327,8868762,8889900,8824792,8759256,8824791,8890327,8911465,8889900,8911038,8845930,8824791,8890327,8911465,8889900,8911038,8845930,8780394,7976598]],11225419,8759256⟩,⟨11,40960,-56,-56,[10,21,32,43,54,65,76],[],[[61214,7798981,8159429,8159429,8159429,8159429,8159429,7798981,0],[56075,360448,360448,184188,360448,184188,360448,360448,0],[71644,236800,236800,196412,0,236800,164290,236800,10011],[779968,121026,38594,779968,684551,779968,0,198675,779968],[61214,983237,1009948,884933,458949,884933,1009948,1009948,0],[3754271,3754271,3701700,1164030,0,1156421,3629256,3754271,3754271],[61214,721093,747805,524485,583965,524485,747805,747805,0]],[[137217,7953277,8313725,8313725,8313725,8313725,8313725,7953277,0],[65536,425984,425984,272653,425984,283530,425984,425984,0],[265201,360448,328170,336909,68389,360448,333736,360448,0],[952767,952767,191349,952767,780056,842739,0,819200,952767],[137216,613244,613244,504063,613244,514940,613244,613244,0],[3938927,3938927,3606198,1059284,0,1019757,3665288,3938927,3938927],[137217,902100,902100,694615,738260,738260,902100,902100,0]],[[0],[61214,7798981,8159429,8159429,8159429,8159429,8159429,7798981,0],[117289,7855056,8215504,8519877,8519877,8519877,8519877,8519877,8519877,8519877,8519877,8519877,8519877,8519877,8159429,7798981,0],[188933,7926700,8287148,8591521,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8756677,8529888,8169440,7808992,10011],[968901,8706668,9067116,9371489,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9536645,9309856,8949408,8588960,789979],[1030115,8767882,9689905,10050353,10354726,10519882,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10546593,10319804,9959356,9598908,8588960,789979],[4784386,12522153,13444176,13804624,14108997,14274153,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14300864,14074075,13713627,13353179,12343231,4544250],[4845600,12583367,13505390,14165269,14525717,14830090,14995246,15021958,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,15048669,14821880,14461432,14100984,13353179,12343231,4544250]],[[0],[137217,7953277,8313725,8313725,8313725,8313725,8313725,7953277,0],[202753,8018813,8379261,8739709,8739709,8739709,8739709,8739709,8739709,8739709,8739709,8739709,8739709,8739709,8379261,7953277,0],[467954,8284014,8644462,9004910,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,9100157,8739709,8379261,7953277,0],[1420721,9236781,9597229,9957677,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,10052924,9692476,9332028,8906044,952767],[1557937,9373997,9850025,10210473,10570921,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10666168,10305720,9945272,9519288,8906044,952767],[5496864,13312924,13788952,14149400,14509848,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14605095,14244647,13884199,13458215,12844971,4891694],[5634081,13450141,14215024,14691052,15051500,15411948,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15507195,15146747,14786299,14360315,13747071,12844971,4891694]],15048669,15507195⟩,⟨12,16384,-30,-32,[11,23,47],[59,71,35],[[1246174,754932,263690,620618,343804,540772,97254,196608,0],[2998092,2506851,1917027,884934,688326,540771,344163,147555,0],[2998093,2408269,1818445,1327203,868451,540771,344163,147555,0]],[[1530718,1153007,1093538,1667584,1289873,1622491,0,958244,761636],[3344603,2966892,2245996,1656172,1197420,860854,533174,336566,0],[3344603,3008037,2287141,1697317,1238565,860854,533174,271909,0]],[[0],[1246174,754932,263690,620618,343804,540772,97254,196608,0],[4244266,3753025,3261783,3618710,3341896,3538864,3095346,3194700,2998092,2506851,1917027,884935,737379,540772,344163,196608,0],[7242359,6751118,6259876,6616803,6339989,6536957,6093439,6192793,5996185,5504944,4915120,4325296,3866543,3538865,3342256,3194701,2998093,2506851,1917027,1327203,868451,540772,344163,196608,0]],[[0],[1530718,1153007,1093538,1667584,1289873,1622491,0,958244,761636],[4875321,4497610,4438141,5012187,4634476,4967094,4589383,4302847,4106239,3728528,3007632,2417808,1959057,1622491,1294810,1098202,761636],[8219924,7883358,7782744,8356790,8020224,8311697,7975131,7647450,7450842,7114276,6736565,6015669,5425845,4967094,4639413,4442805,4106239,3769673,3048777,2458953,2000201,1631376,1370111,1098202,761636]],3276721,4377270⟩,⟨13,49152,-48,-48,[12,25,38,51,64,77],[],[[61214,7569605,7798981,7752954,7752954,7752954,7798981,7569605,0],[354220,400246,400246,16016,400246,0,400246,400246,313979],[1721300,1767327,1589132,1303684,0,1215157,1467932,1767327,1681059],[729344,0,348418,729344,607600,729344,309825,45799,729344],[61215,651039,677750,454431,481142,481142,677750,677750,0],[4234643,4234643,3774210,1327870,0,1263858,3774210,4234643,4234643]],[[137216,7723900,8005554,7907250,7907250,7907250,8005554,7723900,0],[380003,431514,431514,0,431514,17972,431514,431514,431514],[1741499,1793010,1577052,1289894,0,1313433,1475670,1793010,1511357],[597054,545543,204824,597054,356165,517152,0,442102,597054],[137217,869332,869332,672724,635437,672724,869332,869332,0],[4257724,4648199,3665159,1223123,0,1178030,3665159,4648199,4648199]],[[0],[61214,7569605,7798981,7752954,7752954,7752954,7798981,7569605,0],[415434,7923825,8153201,8199227,8199227,8153200,8199227,8199227,8199227,8199227,8199227,8153200,8199227,8199227,8112960,7883584,313979],[2136734,9645125,9874501,9920528,9966554,9966554,9920527,9966554,9966554,9966554,9966554,9966554,9920527,9966554,9966554,9966554,9966554,9966554,9920527,9966554,9966554,9880287,9794019,9564643,1995038],[2866078,10374469,10603845,10649872,10695898,10695898,10649872,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10695898,10649871,10695898,10695898,10609631,10523363,10293987,2724382],[2927293,10435684,11025508,11254884,11300911,11346937,11373648,11373648,11346937,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11373648,11287381,11201113,10971737,10293987,2724382],[7161936,14670327,15260151,15489527,15535554,15581580,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15608291,15522024,15435756,15206380,14528630,6959025]],[[0],[137216,7723900,8005554,7907250,7907250,7907250,8005554,7723900,0],[517219,8103903,8385557,8437068,8437068,8338764,8437068,8437068,8437068,8437068,8437068,8338764,8437068,8437068,8437068,8155414,431514],[2258718,9845402,10127056,10178567,10230078,10230078,10178567,10230078,10230078,10230078,10230078,10230078,10178567,10230078,10230078,10230078,10230078,10230078,10131774,10230078,10230078,10230078,9948425,9666771,1942871],[2855772,10442456,10724110,10775621,10827132,10827132,10775621,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10827132,10747230,10827132,10827132,10827132,10545479,10263825,2539925],[2992989,10579673,11311788,11593442,11644953,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11696464,11414811,11133157,10263825,2539925],[7250713,14837397,15569512,15959987,16241641,16293152,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16344663,16063010,15781356,14912024,7188124]],15608291,16344663⟩,⟨14,24576,-40,-40,[13,27,41,55,69],[],[[61215,710080,642463,419144,564882,419144,642463,736791,0],[290936,38208,235250,67617,0,223319,317647,383297,395228],[4358641,4319702,4252085,1596862,0,1544481,4183994,4479680,4491611],[153990,86373,98304,0,42618,86373,180701,275029,258282],[8093724,8086609,5891831,2165743,0,2165743,5859158,8214763,8258518]],[[137217,988359,894031,729350,719177,697423,894031,988359,0],[446975,0,272121,177793,101437,195765,349568,178672,360445],[4393164,4640986,3999414,1223124,0,1360012,3948317,4543579,4631006],[279162,180858,86530,9980,0,87427,181755,269182,170878],[7936710,8031038,5702967,1975169,0,1975169,5578046,7933631,8021058]],[[0],[61215,710080,642463,419144,564882,419144,642463,736791,0],[352151,1001016,933399,945330,877713,710080,933399,1027727,1093377,1105308,1037691,948179,960110,1054438,1120088,1132019,395228],[4710792,5359657,5320718,5303971,5265032,5197415,5292040,5386368,5480696,5492627,5425010,5436941,5369324,5413079,5507407,5573057,5584988,5596919,5529302,5439790,5534118,5599768,5611699,5623630,4886839],[4864782,5513647,5474708,5457961,5419022,5402275,5446030,5540358,5634686,5646617,5579000,5590931,5523314,5567069,5661397,5755725,5767656,5750909,5711970,5695223,5688108,5782436,5848086,5860017,5871948,5855201,5787584,5809147,5874797,5886728,5898659,5881912,5145121],[12958506,13607371,13600256,13561317,13544570,13505631,13539754,13634082,13728410,13772165,13733226,13716479,13677540,13660793,13755121,13849449,13893204,13905135,13837518,13849449,13781832,13876160,13970488,14014243,14026174,14009427,13970488,13953741,13997199,14062849,14106604,14118535,14130466,14113719,14046102,14089560,14133315,14145246,14157177,14140430,13403639]],[[0],[137217,988359,894031,729350,719177,697423,894031,988359,0],[584192,1435334,1341006,1260480,1166152,1144398,1341006,1435334,1243599,1348804,1254476,1089796,1243599,1337927,1254476,1348804,360445],[4977356,5828498,6076320,5981992,5901466,5807138,5785384,5981992,6076320,6066340,5989790,5895462,5797158,5884585,5978913,6066340,5989790,5979810,5885482,5787178,5881506,5968933,5892383,5979810,4991451],[5256518,6107660,6355482,6261154,6180628,6086300,6076320,6261154,6355482,6345502,6268952,6174624,6076320,6163747,6258075,6345502,6335522,6258972,6164644,6066340,6160668,6248095,6335522,6258972,6248992,6154664,6063261,6150688,6238115,6161565,6248992,6150688,5162329],[13193228,14044370,14292192,14386520,14292192,14211666,14117338,14197864,14292192,14386520,14376540,14299990,14205662,14107358,14194785,14289113,14376540,14366560,14290010,14195682,14097378,14191706,14279133,14366560,14356580,14280030,14185702,14094299,14181726,14269153,14356580,14280030,14270050,14175722,14084319,14171746,14259173,14182623,14270050,14171746,13183387]],13781832,14097378⟩,⟨15,32768,-24,-28,[14,44,74],[59,29],[[261735,107495,3134,16017,55633,0,3134,134206,200521],[327446,334836,203764,131072,0,66314,197386,200521,144888],[1648519,1168352,1444755,486627,0,481784,1389919,1334889,1465961]],[[231195,179502,0,23580,103386,51693,0,131072,93978],[268289,216596,164903,127809,140479,88787,37094,0,131072],[1437709,1386016,1334323,575554,0,593526,1206514,1169420,1300492]],[[0],[261735,107495,3134,16017,55633,0,3134,134206,200521],[589181,596571,465499,392807,383079,390469,459121,462256,527967,535357,404285,331593,200521,331592,397907,401042,345409],[2237700,2245090,2114018,2041326,2031598,2038988,2107640,2110775,2176486,2183876,2052804,1980112,1849040,1980111,2046426,2049561,1993928,2001318,1870246,1797554,1787826,1797553,1863868,1867003,1811370]],[[0],[231195,179502,0,23580,103386,51693,0,131072,93978],[499484,447791,396098,359004,371675,319982,268289,399361,362267,310574,258881,271551,234458,182765,131072,262144,225050],[1937193,1885500,1833807,1796713,1809384,1757691,1705998,1837070,1799976,1748283,1696590,1709260,1672167,1620474,1568781,1699853,1662759,1611066,1559373,1572043,1534950,1483257,1431564,1562636,1525542]],1849040,1568781⟩,⟨16,32768,-40,-24,[15,31,47,63],[79],[[299728,168656,119257,131072,0,119248,97502,63933,195005],[299727,168655,149864,131072,0,131072,97502,63932,195004],[299727,168655,149863,131072,0,131072,97502,63932,195004],[299728,168656,149864,131072,0,131072,97502,63932,195004]],[[311797,180725,90362,103623,90362,110717,90362,0,131072],[311797,180725,201080,221435,90363,221435,101360,0,131072],[311797,180725,90363,143612,90363,110717,53249,0,53249],[311797,180725,201080,221435,90363,221435,120074,0,131072]],[[0],[299728,168656,119257,131072,0,119248,97502,63933,195005],[599455,468383,449592,430800,299728,430800,397230,363660,494732,363660,344869,326077,195005,326077,292507,258937,390009],[899182,768110,749319,730527,599455,730527,696957,663387,794459,663387,644596,625804,494732,625804,592234,558664,689736,558664,539873,521081,390009,521081,487511,453941,585013],[1198910,1067838,1049047,1030255,899183,1030255,996685,963115,1094187,963115,944324,925532,794460,925532,891962,858392,989464,858392,839601,820809,689737,820809,787239,753669,884741,753669,734877,716085,585013,716085,682515,648945,780017]],[[0],[311797,180725,90362,103623,90362,110717,90362,0,131072],[623594,492522,512877,533232,402160,533232,413157,311797,442869,311797,332152,352507,221435,352507,232432,131072,262144],[935391,804319,824674,845029,713957,845029,724954,623595,754666,623595,643949,664304,533232,664304,544229,442870,573941,442870,463224,405756,352507,405756,315393,262144,315393],[1247188,1116116,1136471,1156826,1025754,1156826,1066464,1046109,1066464,965103,1066464,976101,845030,976101,885739,865384,885739,784378,885739,795376,664305,795376,694015,684659,705013,573942,627191,536828,483579,536828,446465,393216,446465]],689737,845030⟩,⟨17,65536,-32,-32,[16,33,50,67],[],[[61214,8487109,9240773,9240773,9240773,9240773,9240773,8487109,0],[72092,587168,548343,587168,587168,587168,564360,587168,0],[61214,2293957,1704133,2293957,2130117,2293957,1704133,2293957,0],[262144,181600,0,262144,262144,262144,0,262144,262144]],[[137217,8641405,9395069,9395069,9395069,9395069,9395069,8641405,0],[0,568061,780931,819755,819755,819755,770053,819755,130494],[137217,2448253,2448253,2448253,2284413,2448253,2448253,2448253,0],[656963,394819,117827,649869,656963,656963,0,656963,656963]],[[0],[61214,8487109,9240773,9240773,9240773,9240773,9240773,8487109,0],[133306,8559201,9312865,9827941,9827941,9827941,9827941,9827941,9827941,9827941,9827941,9827941,9827941,9827941,9240773,8487109,0],[194520,8620415,10853158,11606822,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,12121898,11534730,10781066,8487109,0],[456664,8882559,11115302,11868966,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,12384042,11796874,11043210,8749253,262144]],[[0],[137217,8641405,9395069,9395069,9395069,9395069,9395069,8641405,0],[137217,8641405,9395069,9963130,10176000,10214824,10214824,10214824,10214824,10214824,10214824,10214824,10214824,10214824,9525563,8771899,130494],[274434,8778622,11089658,11843322,12411383,12624253,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,12663077,11973816,11220152,8771899,130494],[931397,9435585,11746621,12500285,13068346,13281216,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,13320040,12630779,11877115,9428862,787457]],12384042,13320040⟩,⟨18,24576,-14,-16,[17,53],[71,35],[[465946,564250,821374,526462,0,463932,594531,496227,594531],[325147,226843,325147,393216,98304,0,98304,355428,453732]],[[470849,550416,648720,747024,0,610043,511739,413435,315131],[431893,333589,235285,136981,98304,0,98304,196608,276175]],[[0],[465946,564250,821374,526462,0,463932,594531,496227,594531],[791093,889397,1146521,1048217,1146521,1214590,919678,821374,919678,1176802,1275106,987747,819360,949959,1048263,949959,1048263]],[[0],[470849,550416,648720,747024,0,610043,511739,413435,315131],[902742,982309,1080613,1178917,1080613,1041936,943632,845328,747024,845328,943632,1023199,806651,886218,787914,689610,591306]],821374,747024⟩,⟨19,73728,-32,-32,[18,37,56,75],[],[[61214,7569605,7839281,7740977,7833715,7744875,7839281,7569605,0],[108754,19914,114321,16017,58113,0,114321,16017,108754],[61214,1376453,1113819,1382020,1087108,1376453,1113819,1382020,0],[137932,3292,134034,45194,0,29178,85344,45194,137932]],[[137217,7723901,8046014,7947710,7988010,7947710,8046014,7723901,0],[187124,130562,192691,113862,134687,119428,192691,124995,0],[137217,1536315,1262548,1530749,1241403,1536315,1262548,1530749,0],[165370,97674,159803,92108,34992,97674,52854,92108,0]],[[0],[61214,7569605,7839281,7740977,7833715,7744875,7839281,7569605,0],[169968,7678359,7948035,7859195,7953602,7855298,7948036,7859196,7953602,7855298,7948036,7859196,7953602,7855298,7948035,7678359,108754],[231182,7739573,9054812,9324488,9235648,9330055,9241215,9335622,9237318,9330056,9241216,9335622,9237318,9330056,9241216,9335622,9237318,9330056,9241216,9335622,9237318,9330055,9060379,7678359,108754],[369114,7877505,9192744,9462420,9373580,9467987,9379147,9473554,9375250,9469656,9380816,9473554,9375250,9469656,9380816,9473554,9375250,9469656,9380816,9473554,9375250,9469656,9380816,9473554,9375250,9467988,9380816,9473554,9375250,9467987,9198311,7816291,246686]],[[0],[137217,7723901,8046014,7947710,7988010,7947710,8046014,7723901,0],[324341,7911025,8233138,8176576,8238705,8159876,8233138,8176576,8238705,8171009,8180701,8165442,8238705,8171009,8046014,7723901,0],[461558,8048242,9447340,9769453,9712891,9775020,9707325,9769454,9712891,9775020,9707325,9769454,9712891,9775020,9707325,9769454,9701758,9775020,9707324,9769454,9701758,9576763,9254650,7723901,0],[626928,8213612,9612710,9934823,9878261,9940390,9872695,9934824,9878261,9940390,9872695,9934824,9878261,9940390,9872695,9934824,9867128,9940390,9872694,9934824,9867128,9929257,9872694,9827874,9867128,9822308,9861562,9793866,9701758,9576763,9254650,7723901,0]],9375250,9867128⟩,⟨20,32768,-18,-16,[19],[59,79,39],[[10485760,8257536,6291456,4587520,3145728,1966080,1048576,393216,0]],[[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[0],[10485760,8257536,6291456,4587520,3145728,1966080,1048576,393216,0]],[[0],[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],-131072,0⟩,⟨21,49152,-24,-24,[20,41,62],[],[[754672,413369,230692,16017,88401,0,243472,440080,693458],[754672,516671,320063,11632,84016,0,243472,440080,689073],[670656,631218,434610,196608,0,196608,449986,646594,605057]],[[682581,485973,276585,79977,94603,0,305836,502444,545364],[587978,602604,393216,196608,0,14626,211234,407842,604450],[587978,545059,335671,139063,0,196608,393216,589824,604450]],[[0],[754672,413369,230692,16017,88401,0,243472,440080,693458],[1509344,1271343,1074735,770689,843073,754672,998144,1194752,1448130,1210129,1013521,705090,777474,693458,936930,1133538,1382531],[2180000,2140562,1943954,1705953,1513729,1705952,1959330,2155938,2118786,2079348,1882740,1644739,1448131,1644738,1898116,2094724,2053187,2013749,1817141,1579139,1386916,1583524,1832517,2029125,1987588]],[[0],[682581,485973,276585,79977,94603,0,305836,502444,545364],[1270559,1285185,1088577,879189,682581,697207,893815,1090423,1287031,1147968,938580,741972,699053,713678,910286,1106894,1149814],[1858537,1873163,1830244,1633636,1424248,1467167,1663775,1860383,1875009,1889635,1693027,1483639,1287031,1483639,1680247,1876855,1891481,1752418,1543030,1346422,1303503,1500110,1696718,1739638,1754264]],1448131,1287031⟩,⟨22,40960,-24,-24,[21,43,65],[],[[663212,571348,407508,163840,0,163840,407508,598059,658072],[647195,419544,255704,91864,0,60013,223853,414405,658072],[1062868,819200,655360,163840,0,163840,639526,830077,1057728]],[[640993,605153,414602,163840,0,163840,414602,605153,569312],[640993,390231,199680,35840,0,163840,327680,518231,354391],[682071,845911,655360,163840,0,163840,368758,559309,810071]],[[0],[663212,571348,407508,163840,0,163840,407508,598059,658072],[1310407,1218543,1054703,827052,663212,811035,1054703,1245254,1321284,1229420,1065580,821912,658072,821913,1065580,1256131,1316144],[2373275,2281411,2117571,1889920,1726080,1873903,2117571,2308122,2384152,2292288,2128448,1884780,1720940,1884781,2128448,2318999,2379012,2287148,2123308,1879640,1715800,1895657,2123308,2313859,2373872]],[[0],[640993,605153,414602,163840,0,163840,414602,605153,569312],[1281986,1246146,1055595,804833,640993,804833,1055595,1246146,1210305,959544,768993,605153,768993,932833,1123384,1087543,923703],[1964057,2127897,2092057,1901506,1710955,1486904,1737666,1928217,2092057,2056217,1865666,1614904,1451064,1614904,1865666,2056217,2020376,1769615,1579064,1415224,1579064,1742904,1933455,1897614,1733774]],1720941,1451064⟩,⟨23,90112,-24,-24,[22,45,68],[],[[61214,8257733,8738330,8792944,8563568,8792944,8738330,8257733,0],[61214,3670213,3528219,3582832,3615600,3582832,3528219,3670213,0],[61214,2064581,1704133,1977200,1780592,1977200,1704133,2064581,0]],[[137217,8412029,8805245,8859858,8717864,8859858,8805245,8412029,0],[137217,3824509,3682514,3737127,3769895,3737127,3682514,3824509,0],[137217,2218877,1858429,2131496,1934888,2131496,1858429,2218877,0]],[[0],[61214,8257733,8738330,8792944,8563568,8792944,8738330,8257733,0],[122428,8318947,11927946,12408543,12463157,12321163,12463157,12408544,12375776,12408544,12463157,12321163,12463157,12408543,11927946,8257733,0],[183642,8380161,11989160,13992527,14473124,14527738,14385744,14527738,14473125,14440357,14473125,14527738,14385744,14527738,14473125,14440357,14473125,14527738,14385744,14527738,14473124,13992527,11927946,8257733,0]],[[0],[137217,8412029,8805245,8859858,8717864,8859858,8805245,8412029,0],[274434,8549246,12236538,12629754,12684367,12542373,12684367,12629754,12596985,12629754,12684367,12542373,12684367,12629754,12236538,8412029,0],[411651,8686463,12373755,14455415,14848631,14903244,14761250,14903244,14848631,14815863,14848631,14903244,14761250,14903244,14848631,14815863,14848631,14903244,14761250,14903244,14848631,14455415,12236538,8412029,0]],14385744,14761250⟩,⟨24,32768,-8,-8,[23,47],[71],[[0,917504,786432,655360,786432,1179648,1835008,2490368,3407872],[0,655360,524288,393216,524288,917504,1572864,2490368,3407872]],[[0,917504,786432,655360,786432,1179648,1835008,2490368,3407872],[0,655360,524288,393216,524288,917504,1572864,2490368,3407872]],[[0],[0,917504,786432,655360,786432,1179648,1835008,2490368,3407872],[0,917504,1572864,1441792,1310720,1441792,1835008,2490368,3407872,4325376,4194304,4063232,4194304,4587520,5242880,5898240,6815744]],[[0],[0,917504,786432,655360,786432,1179648,1835008,2490368,3407872],[0,917504,1572864,1441792,1310720,1441792,1835008,2490368,3407872,4325376,4194304,4063232,4194304,4587520,5242880,5898240,6815744]],1310720,1310720⟩,⟨25,81920,-24,-24,[24,49,74],[],[[61215,1605830,1278150,1577170,1315026,1561153,1278150,1605830,0],[381581,98577,264036,42728,341748,0,333531,71387,370408],[618483,356339,655360,327680,0,316506,644186,262313,607310]],[[137217,1776142,1566149,1731465,1469321,1731465,1432445,1760125,0],[419921,120901,323093,113100,186645,0,186645,28660,215305],[747601,560956,634501,327680,0,327680,655360,356340,618484]],[[0],[61215,1605830,1278150,1577170,1315026,1561153,1278150,1605830,0],[442796,1987411,1704407,1958751,1696607,1947578,1659731,1987411,1704407,1976238,1648558,1947578,1685434,1939361,1677217,1976238,370408],[1061279,2605894,2343750,2642771,2359767,2614111,2351967,2631597,2348593,2642771,2359767,2631598,2303918,2631597,2348593,2620424,2332577,2631598,2329620,2583547,2321403,2620424,2284527,2583548,977718]],[[0],[137217,1776142,1566149,1731465,1469321,1731465,1432445,1760125,0],[557138,2196063,1986070,2151386,1889242,2151386,1852366,2180046,1881026,2083218,1873225,1946770,1760125,1946770,1788785,1975430,215305],[1304739,2943664,2757019,2898987,2712342,2898987,2712342,2927647,2741002,2830819,2644174,2806746,2507726,2835406,2536386,2798530,2536386,2701702,2491709,2602130,2444145,2630790,2407269,2593914,833789]],2303918,2507726⟩,⟨26,49152,-24,-24,[25,51,77],[],[[935745,739137,377382,180774,0,180774,377382,765848,914771],[919728,723120,393216,196608,0,164757,361365,749831,930605],[1328961,1148187,786432,196608,0,196608,569240,1159064,1323822]],[[862936,772942,384476,187868,0,187868,384476,772942,674208],[871676,675068,286602,98734,0,196608,384477,772942,585074],[1179648,1376256,786432,196608,0,196608,499830,1089654,1277522]],[[0],[935745,739137,377382,180774,0,180774,377382,765848,914771],[1855473,1658865,1462257,1132353,935745,1100502,1297110,1685576,1866350,1669742,1307987,1111379,930605,1127213,1515679,1696453,1845376],[3184434,3003660,2807052,2610444,2280540,2429463,2626071,3014537,3195311,3014537,2817929,2456175,2259567,2456174,2844640,3025414,3190172,2993564,2631809,2435201,2286277,2674743,2855517,3020275,3169198]],[[0],[862936,772942,384476,187868,0,187868,384476,772942,674208],[1734612,1644618,1448010,1059544,871676,1059544,1256152,1644618,1545884,1358016,969550,772942,969550,1157419,1545884,1447150,1259282],[2914260,3110868,3020874,2824266,2435800,2247932,2435800,2824266,3020874,2922140,2734272,2345806,2149198,2345806,2734272,2922140,2823406,2635538,2247072,2059204,2247073,2635538,2823406,2724672,2536804]],2259567,2149198⟩,⟨27,73728,-24,-24,[26,53,80],[],[[574746,564842,269930,9903,0,25920,320832,615744,641663],[574746,564843,304816,9904,0,25920,320832,615744,641664],[574746,564843,269931,9904,0,25920,320832,615744,641664]],[[478689,492959,294912,0,14270,66021,187008,481920,533671],[478689,492959,198047,0,14270,66021,360933,481919,533671],[478689,492959,138958,0,14270,66021,187007,481919,533671]],[[0],[574746,564842,269930,9903,0,25920,320832,615744,641663],[1149492,1139589,1129685,869658,574746,600666,895578,1190490,1216410,1206506,946479,651567,641664,936576,1231488,1257408,1283327],[1724238,1714335,1704432,1694528,1434501,1175412,1470324,1765236,1791156,1781253,1771349,1511322,1216410,1511322,1806234,1832154,1858074,1848170,1588143,1293231,1552320,1847232,1873152,1899072,1924991]],[[0],[478689,492959,294912,0,14270,66021,187008,481920,533671],[957378,971648,985918,787871,492959,544710,839622,960609,1012360,1026630,828583,533671,547941,842853,963839,1015591,1067342],[1436067,1450337,1464607,1478877,1280830,1023399,1318311,1439298,1491049,1505319,1519589,1321542,1026630,1321542,1442528,1494280,1546031,1560301,1362254,1067342,1324772,1445758,1497510,1549262,1601013]],1216410,1026630⟩,⟨28,49152,-16,-16,[27,55],[],[[356978,488608,685216,488608,0,335767,532375,216030,19422],[665794,349449,152841,349449,393216,196608,0,196608,328238]],[[185586,382194,618492,531966,0,531966,394563,197955,1347],[617145,420537,223929,86526,283134,86526,0,196608,432906]],[[0],[356978,488608,685216,488608,0,335767,532375,216030,19422],[1022772,1154402,1351010,1154402,838057,1034665,1198169,881824,685216,881824,1013454,816846,532375,728983,860613,544268,347660]],[[0],[185586,382194,618492,531966,0,531966,394563,197955,1347],[802731,999339,1235637,1149111,952503,1149111,1011708,815100,618492,815100,1051398,964872,728574,964872,827469,630861,434253]],685216,618492⟩,⟨29,114688,-16,-16,[28,57],[],[[10617029,10158277,10617029,11075781,11010245,11075781,10617029,10158277,0],[0,4755879,4297127,3838375,3903911,3838375,4297127,4755879,4297127]],[[137217,10312573,10771325,11230077,11164541,11230077,10771325,10312573,0],[137217,4971388,4512636,4053884,4119420,4053884,4512636,4971388,0]],[[0],[10617029,10158277,10617029,11075781,11010245,11075781,10617029,10158277,0],[10617029,15372908,14914156,15372908,15831660,15766124,15831660,15372908,14914156,15372908,15831660,15766124,15831660,15372908,14914156,14455404,4297127]],[[0],[137217,10312573,10771325,11230077,11164541,11230077,10771325,10312573,0],[274434,10449790,15283961,15742713,16201465,16135929,16201465,15742713,15283961,15742713,16201465,16135929,16201465,15742713,15283961,10312573,0]],14914156,15283961⟩,⟨30,32768,0,-4,[],[59,29],[],[],[[0]],[[0]],0,(-524288)⟩,⟨31,122880,-16,-16,[30,61],[],[[9830597,9339077,9830597,10322117,10191045,10322117,9830597,9339077,0],[0,4297127,3805607,3314087,3445159,3314087,3805607,4297127,3805607]],[[137217,9493373,9984893,10476413,10345341,10476413,9984893,9493373,0],[137217,4512636,4021116,3529596,3660668,3529596,4021116,4512636,0]],[[0],[9830597,9339077,9830597,10322117,10191045,10322117,9830597,9339077,0],[9830597,14127724,13636204,14127724,14619244,14488172,14619244,14127724,13636204,14127724,14619244,14488172,14619244,14127724,13636204,13144684,3805607]],[[0],[137217,9493373,9984893,10476413,10345341,10476413,9984893,9493373,0],[274434,9630590,14006009,14497529,14989049,14857977,14989049,14497529,14006009,14497529,14989049,14857977,14989049,14497529,14006009,9493373,0]],13636204,14006009⟩,⟨32,65536,-16,-16,[31,63],[],[[284366,118590,39837,33366,204629,6472,0,248123,356458],[0,108335,356458,349986,151829,323092,316621,237868,72092]],[[381760,119616,47698,10945,237467,18039,0,262144,248209],[133551,119616,381760,363721,144293,370815,334062,262144,0]],[[0],[284366,118590,39837,33366,204629,6472,0,248123,356458],[284366,392701,640824,634352,468576,607458,600987,554615,356458,604581,712916,706444,571215,679550,673079,594326,428550]],[[0],[381760,119616,47698,10945,237467,18039,0,262144,248209],[515311,501376,763520,745481,526053,752575,715822,643904,381760,643904,629969,611930,632959,619024,582271,510353,248209]],356458,381760⟩,⟨33,81920,-16,-16,[32,65],[],[[0,327680,655360,1619328,1890604,1562924,727870,400190,72510],[1818094,1490414,655360,327680,0,271276,598956,1562924,1890604]],[[5567,333247,660927,1643967,1966080,1638400,655360,327680,0],[1966080,1638400,655360,327680,0,322113,649793,1632833,1960513]],[[0],[0,327680,655360,1619328,1890604,1562924,727870,400190,72510],[1818094,2145774,2473454,3437422,3708698,3381018,3053338,2218284,1890604,2218284,3182252,3509932,3781208,3453528,2618474,2290794,1963114]],[[0],[5567,333247,660927,1643967,1966080,1638400,655360,327680,0],[1971647,2299327,2627007,3610047,3932160,3604480,3276800,2293760,1966080,2293760,3276800,3604480,3926593,3598913,2615873,2288193,1960513]],1890604,1966080⟩,⟨34,65536,-16,-16,[33,67],[],[[0,262144,524288,262144,370929,246127,508271,273021,10877],[513411,251267,16017,278161,153359,262144,0,262144,524288]],[[267711,529855,513411,251267,412253,262144,524288,262144,0],[529855,267711,5567,267711,117602,278588,16444,0,262144]],[[0],[0,262144,524288,262144,370929,246127,508271,273021,10877],[513411,775555,1037699,775555,884340,802449,1021682,786432,524288,786432,1048576,786432,895217,770415,1032559,797309,535165]],[[0],[267711,529855,513411,251267,412253,262144,524288,262144,0],[797566,1059710,1043266,781122,942108,791999,1054143,791999,529855,791999,775555,802876,674397,524288,786432,524288,262144]],524288,529855⟩,⟨35,98304,-16,-16,[34,69],[],[[0,393216,786432,1385390,1097327,1369374,858943,465727,72511],[1312879,919663,409232,16016,288063,0,393216,992174,1385390]],[[5567,398783,791999,1356969,1181186,1374940,554137,393216,0],[1374940,981724,393216,0,193754,17971,411187,976157,1369373]],[[0],[0,393216,786432,1385390,1097327,1369374,858943,465727,72511],[1312879,1706095,2099311,2698269,2410206,2682253,2289037,1778606,1385390,1778606,2377564,2770780,2482717,2754764,2244333,1851117,1457901]],[[0],[5567,398783,791999,1356969,1181186,1374940,554137,393216,0],[1380507,1773723,2166939,2731909,2556126,2749880,2356664,1768156,1374940,1768156,2333126,2726342,2550559,2744313,1923510,1762589,1369373]],1385390,1374940⟩,⟨36,49152,2,0,[],[71,35],[],[],[[0]],[[0]],-196608,0⟩,⟨37,147456,-16,-16,[36,73],[],[[8159429,7569605,8159429,8356037,8421573,8061125,8159429,7569605,0],[0,2920871,2331047,2429351,2068903,2134439,2331047,2920871,2331047]],[[137217,7723901,8313725,8510333,8575869,8215421,8313725,7723901,0],[137217,3136380,2546556,2644860,2284412,2349948,2546556,3136380,0]],[[0],[8159429,7569605,8159429,8356037,8421573,8061125,8159429,7569605,0],[8159429,11080300,10490476,11080300,11276908,11342444,10981996,11080300,10490476,11080300,11276908,11342444,10981996,11080300,10490476,9900652,2331047]],[[0],[137217,7723901,8313725,8510333,8575869,8215421,8313725,7723901,0],[274434,7861118,10860281,11450105,11646713,11712249,11351801,11450105,10860281,11450105,11646713,11712249,11351801,11450105,10860281,7723901,0]],10490476,10860281⟩,⟨38,73728,-16,-16,[37,75],[],[[0,275181,570093,275181,570093,275181,570093,305789,10877],[559216,264304,0,294912,0,294912,0,294912,570093]],[[83644,294912,589824,305362,600274,317767,589824,294912,0],[600274,305362,10450,282507,0,294912,10450,305362,516630]],[[0],[0,275181,570093,275181,570093,275181,570093,305789,10877],[559216,834397,1129309,834397,1129309,865005,1129309,865005,570093,865005,1140186,865005,1140186,865005,1140186,875882,580970]],[[0],[83644,294912,589824,305362,600274,317767,589824,294912,0],[683918,895186,1190098,905636,1200548,918041,1190098,895186,600274,895186,1106454,905636,1116904,895186,1106454,811542,516630]],570093,600274⟩,⟨39,98304,-16,-16,[38,77],[],[[0,393216,786432,1966080,3145728,2038590,858942,465726,72510],[3073218,2680002,1500354,393216,0,393216,1572864,2752512,3145728]],[[5567,398783,791999,1971647,3151295,1966080,786432,393216,0],[3151295,2758079,1513903,393216,0,393216,1572864,2752512,3145728]],[[0],[0,393216,786432,1966080,3145728,2038590,858942,465726,72510],[3073218,3466434,3859650,5039298,6218946,5825730,4718592,3538944,3145728,3538944,4718592,5898240,6291456,5184318,4004670,3611454,3218238]],[[0],[5567,398783,791999,1971647,3151295,1966080,786432,393216,0],[3156862,3550078,3943294,5122942,6302590,5909374,4724159,3544511,3151295,3544511,4724159,5903807,6297023,5111808,3932160,3538944,3145728]],3145728,3151295⟩,⟨40,65536,-2,0,[],[79,39],[],[],[[0]],[[0]],-262144,0⟩]
set_option maxRecDepth 200000 in
private def k978_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[(3,1),(13,0)],[(14,0)],[(4,1),(15,0)],[(16,0)],[(0,3),(1,2),(5,1),(17,0)],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[],[(24,0)],[(1,3),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[],[(30,0)],[(12,1),(31,0)],[(6,2),(32,0)],[],[],[(0,4),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,3),(8,1)],[(16,1)],[],[(0,5),(1,4),(5,2),(9,2),(17,1)],[],[(3,2),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,6),(2,4),(11,1),(20,1)],[(4,4)],[(1,5),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,5),(14,2)],[(1,6),(9,3),(25,1)],[(6,4)],[(0,7),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,3),(7,4),(28,1)],[],[],[],[(30,1)],[(8,2),(18,2)],[(12,3),(31,1)],[(4,6)],[(0,8),(6,5),(19,2),(32,1)],[],[],[(2,6),(20,2)]]
private def k978_domMs : List Nat := [290209229724188672,288235049080324096,722968486818611200,1224979098662600704,722968486818611200,268439552,722968486818611200,75631650790393716437008,76075602139519403450384,76187394984273544534032,75707385652683918549008,284545648047814128697408,75707383260137489702928,76187394984273544529936,113966290783232268994576,265082054263857935321104,75706160673585255948304,265651579472666387874884,75707385652683918549008,284545648047814128697408,226710484718735801714704,76187394984273544534032,75706160678258180366352,613907660822705613439230,76074377160420740849680,265082054263857935321104,265082054263857935321104,284545657054979023766592,75558874947111127875584,302231454903657293676544,75560099926209790476288,190098327432804985537660,190096039604194248330296,76261150435370990587920,1199038400044346705016,512,75707241537486713790464,189524190537909252163640,1199056431966323016828,9223372036854775808,290209229724188672,616268844064140436046078,290209229724188672,190098318425605596611644,284545657090197889811520,76075597636057215033360,290209229724188672,7083567773956203479294,722968486818611200,190093715746752198673532,76075597636057215033360,190098318425605596578940,290209229724188672,616268844064140436046078,76187394993207076509712,899610833053842682544196,76703903827270943928336,148798958282776518672,290209229724188672,1,290209229724188672,517733910142891614224,284541045404145102947396,190098327432804985537660,76187394913904800352272,616268844064140436046078,290209229724188672,188894659367596860703868,76074372656958552432656,620991210547010081259774,290209229724188672,1208925819614629174706176,290209229724188672,443946933830873538576,284527210346124180258884,190093715746752198673532,76187394984273544517648,620991210547010081259774,290209229724188672,256,265082054263857935321104]
set_option maxRecDepth 200000 in
private def k978_domL : List (List Nat) := [[22,30,31,32,38,39,40,41,42,48,49,50,58],[22,38,42,58],[21,23,29,33,47,51,57,59],[20,24,56,60],[21,23,29,33,47,51,57,59],[12,28],[21,23,29,33,47,51,57,59],[4,12,13,14,20,24,28,34,36,37,44,46,66,76],[4,13,14,20,24,34,36,43,44,46,52,56,60,66,67,68,76],[4,11,12,14,15,19,25,34,36,44,46,55,61,65,69,76],[4,13,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,76],[6,26,35,44,53,62,64,70,74,75,76,77],[4,13,20,21,23,24,36,37,43,44,56,57,59,60,67,76],[4,11,14,15,19,25,34,36,44,46,55,61,65,69,76],[4,11,15,25,27,36,44,45,61,65,69,75,76],[4,11,15,19,25,27,36,44,45,55,61,65,69,75,76,77],[4,13,21,23,29,33,36,37,43,44,47,51,57,59,67,76],[2,6,10,16,18,26,44,45,54,64,70,75,76,77],[4,13,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,76],[6,26,35,44,53,62,64,70,74,75,76,77],[4,11,19,27,36,44,45,65,76,77],[4,11,12,14,15,19,25,34,36,44,46,55,61,65,69,76],[4,13,21,23,29,33,36,37,38,42,43,44,47,51,57,59,67,76],[1,2,3,4,5,6,7,17,18,27,36,45,54,73,79],[4,13,14,34,36,43,44,46,52,66,67,68,76],[4,11,15,19,25,27,36,44,45,55,61,65,69,75,76,77],[4,11,15,19,25,27,36,44,45,55,61,65,69,75,76,77],[6,10,16,26,44,54,62,64,70,74,75,76,77],[21,22,23,29,33,36,38,42,44,47,51,57,58,59,76],[78],[20,21,22,23,24,29,33,36,38,42,44,47,51,56,57,58,59,60,76],[2,3,4,5,6,10,16,26,27,35,44,45,54,62,64,70,75,77],[3,4,5,10,11,15,16,19,25,27,35,44,45,55,61,64,70,75,77],[4,12,14,25,34,36,44,46,52,61,65,66,69,76],[3,4,5,6,10,16,27,36,45,64,70],[9],[13,20,23,24,36,37,43,44,47,51,56,59,60,67,76],[3,4,5,11,15,19,25,27,35,44,45,55,61,65,69,75,77],[2,3,4,5,6,10,16,18,27,44,45,54,64,70],[63],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,18,27,36,45,54,71,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,10,15,16,26,35,44,45,53,62,64,70,75,77],[6,10,16,26,27,35,44,45,54,62,64,70,74,75,76,77],[4,13,14,20,24,34,36,37,43,44,46,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,18,27,36,45,54,71,72],[21,23,29,33,47,51,57,59],[2,3,4,5,6,10,16,18,26,27,44,45,54,64,70,75,77],[4,13,14,20,24,34,36,37,43,44,46,56,60,66,67,68,76],[2,3,4,5,6,10,16,26,35,44,45,53,62,64,70,75,77],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,18,27,36,45,54,71,73,79],[4,11,12,14,15,19,25,34,36,37,43,44,46,55,61,65,69,76],[2,6,17,18,26,27,44,45,54,71,73,74,75,76,77,79],[4,12,13,14,19,25,34,36,37,43,44,46,55,61,65,66,67,68,69,76],[4,13,20,24,36,37,43,44,56,60,67],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,13,14,20,24,34,36,37,43,44,46,56,60,66,67,68],[2,6,10,16,18,26,27,44,45,54,64,70,74,75,76,77],[2,3,4,5,6,10,16,26,27,35,44,45,54,62,64,70,75,77],[4,11,14,15,19,25,34,36,44,55,61,65,69,76],[1,2,3,4,5,6,7,17,18,27,36,45,54,71,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,16,27,35,44,45,75,77],[4,13,14,34,36,37,43,44,46,66,67,68,76],[1,2,3,4,5,6,7,17,18,27,36,45,54,71,72,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,13,14,20,24,36,37,43,44,46,56,60,67,68],[2,6,16,26,27,35,44,45,54,62,70,74,75,76,77],[2,3,4,5,6,10,16,18,26,27,44,45,54,64,70,75,77],[4,11,12,15,19,25,34,36,44,46,55,61,65,69,76],[1,2,3,4,5,6,7,17,18,27,36,45,54,71,72,73,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[4,11,15,19,25,27,36,44,45,55,61,65,69,75,76,77]]
private def k978_rows2 : List Int := [3620,4260,4512,5152,4712,6552,4752,5467,4353,6877,787,9973,979,6911,8433,8475,139,10870,998,7761,8308,7112,2548,13486,6260,7700,8553,10686,1908,28240,2164,10332,8098,6825,9612,36700,2933,7624,6858,36100,3620,14038,3620,9442,11583,5108,3620,15758,4752,10813,5285,10137,3620,12529,6740,12384,6048,4468,3620,57472,3620,4724,11341,10336,6884,14805,3620,9291,6004,12142,3620,55168,3620,5492,12196,10135,6845,14748,3620,51328,8583]
private def k978_cols2 : List Int := [0,17490,11075,7815,6849,7781,11108,17568,0,0,8974,3995,1460,672,1455,3982,8955,17538,11057,3994,0,-1812,-2324,-1812,0,3982,11078,7796,1452,-1812,-2972,-3296,-2972,-1812,1442,7842,6849,672,-2324,-3296,-3620,-3296,-2324,672,6860,7796,1442,-1812,-2972,-3296,-2972,-1812,1427,7880,11116,3982,0,-1812,-2324,-1812,0,3982,11120,0,8935,3982,1442,672,1442,3982,8967,17434,27499,17447,11086,7798,6801,7763,0,17394,0]
set_option maxRecDepth 200000 in
private def k978_bands2 : List BandAny := [.b0 30 8 0 (-4) [29,59],.b0 36 12 2 0 [35,71],.b0 40 16 (-2) 0 [39,79],.b1 6 2 (-70) (-76) [5,11,17,23,41,47,53,65,77] [59,71,35,29] [[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80]] [[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48]] [[0],[0,10,20,30,40,50,60,70,80],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560,570,580,590,600,610,620,630,640],[0,10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160,170,180,190,200,210,220,230,240,250,260,270,280,290,300,310,320,330,340,350,360,370,380,390,400,410,420,430,440,450,460,470,480,490,500,510,520,530,540,550,560,570,580,590,600,610,620,630,640,650,660,670,680,690,700,710,720]] [[0],[0,6,12,18,24,30,36,42,48],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288,294,300,306,312,318,324,330,336],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288,294,300,306,312,318,324,330,336,342,348,354,360,366,372,378,384],[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,258,264,270,276,282,288,294,300,306,312,318,324,330,336,342,348,354,360,366,372,378,384,390,396,402,408,414,420,426,432]] 352 228,.b1 7 6 (-88) (-88) [6,13,20,27,34,41,48,55,62,69,76] [] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0,.b1 8 4 (-50) (-48) [7,15,23,31,47,55,63] [71,79,39] [[0,549,534,559,537,569,534,566,48],[0,4,10,5,21,6,31,8,41],[38,3,27,0,25,2,35,3,36],[120,123,130,133,0,143,150,154,160],[147,150,157,160,167,170,177,0,200],[1067,992,1077,461,0,541,1097,1018,1107],[116,123,126,133,0,143,147,153,157]] [[12,562,431,565,548,570,431,572,0],[13,0,12,11,21,13,25,27,29],[187,174,182,184,195,187,269,271,0],[152,154,119,158,0,162,59,165,167],[258,0,244,246,248,250,252,254,255],[1020,1021,1023,424,0,148,1031,962,1035],[152,154,119,158,0,162,78,166,168]] [[0],[0,549,534,559,537,569,534,566,48],[0,549,553,559,563,570,573,580,574,590,575,600,578,610,575,607,89],[38,587,591,597,601,608,611,618,612,628,613,638,616,648,613,645,610,635,613,645,614,646,611,643,125],[158,707,711,717,721,728,731,738,741,748,751,758,762,768,772,778,782,788,792,798,802,808,799,805,789,795,799,805,800,806,797,803,285],[305,854,858,864,868,875,878,885,888,907,911,917,921,928,931,938,941,948,951,958,962,968,972,978,982,988,992,998,1002,1008,999,1005,989,995,999,1005,1000,1006,997,1003,485],[1372,1921,1925,1931,1935,1942,1945,1952,1955,1974,1978,1984,1988,1995,1998,2005,2008,2015,2018,2025,2029,2035,2039,2045,2049,2055,2059,2065,2069,2075,2079,2085,2089,2095,2099,2105,2109,2115,2106,2112,2096,2102,2106,2112,2107,2113,2104,2110,1592],[1488,2037,2044,2048,2054,2058,2065,2068,2075,2090,2097,2101,2107,2111,2118,2121,2128,2131,2138,2142,2148,2152,2158,2162,2168,2172,2178,2182,2188,2192,2198,2202,2208,2212,2218,2222,2228,2232,2238,2242,2248,2252,2258,2262,2268,2272,2265,2269,2255,2259,2265,2269,2266,2270,2263,2267,1749]] [[0],[12,562,431,565,548,570,431,572,0],[25,575,562,578,573,583,576,587,589,591,592,595,597,599,599,601,29],[212,762,749,765,760,770,763,844,846,847,849,852,854,856,858,860,862,864,866,868,870,870,872,601,29],[364,914,916,917,920,922,924,996,998,1000,1002,1004,1006,1008,1010,1012,1014,1016,1018,1020,1022,1024,1026,1028,1030,1032,1033,1035,1037,1037,1039,768,196],[622,1172,1174,1175,1178,1180,1182,1254,1256,1258,1260,1262,1264,1266,1268,1270,1272,1274,1276,1278,1280,1282,1284,1286,1288,1290,1291,1293,1295,1295,1297,1284,1286,1287,1289,1291,1292,1293,1294,1023,451],[1642,2192,2194,2195,2198,2200,2202,2274,2276,2278,2280,2282,2284,2286,2288,2290,2292,2294,2296,2298,2300,2302,2304,2306,2308,2310,2311,2313,2315,2317,2319,2321,2323,2325,2326,2328,2330,2330,2332,2319,2321,2322,2324,2326,2327,2328,2329,2058,1486],[1794,2344,2346,2348,2350,2352,2354,2426,2428,2430,2432,2434,2436,2438,2440,2442,2444,2446,2448,2450,2452,2454,2456,2458,2460,2462,2464,2466,2468,2470,2472,2474,2476,2478,2479,2481,2483,2485,2487,2489,2491,2493,2494,2496,2498,2498,2500,2487,2489,2490,2492,2494,2495,2496,2497,2226,1654]] 2172 2460,.b1 9 6 (-54) (-56) [8,17,26,44,53,62,80] [71,35] [[0,885,827,869,883,885,827,885,48],[74,17,74,73,0,33,74,74,60],[32,21,0,32,32,32,32,32,32],[96,85,96,23,96,0,96,22,96],[1013,1013,837,253,0,191,726,1013,1013],[338,327,338,154,0,161,285,314,338],[24,13,24,24,24,24,24,0,24]] [[11,880,868,880,894,880,868,896,0],[82,58,71,47,23,9,12,24,0],[82,58,69,47,60,0,47,23,36],[220,138,247,70,0,126,225,201,213],[804,807,792,119,782,0,643,773,786],[167,143,156,0,144,120,133,109,122],[57,33,46,22,35,11,22,0,11]] [[0],[0,885,827,869,883,885,827,885,48],[74,959,902,959,958,959,957,959,959,959,958,959,959,959,959,945,108],[106,991,980,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,977,140],[202,1087,1076,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1073,236],[1215,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2086,1249],[1553,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2424,1587],[1577,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2462,2448,1611]] [[0],[11,880,868,880,894,880,868,896,0],[93,962,950,962,976,962,965,978,954,967,943,919,905,908,920,896,0],[175,1044,1032,1044,1058,1044,1047,1060,1036,1049,1025,1038,1014,1027,1003,1014,990,1003,980,956,967,944,956,932,36],[395,1264,1252,1291,1279,1291,1305,1291,1294,1307,1283,1296,1272,1285,1261,1274,1250,1263,1239,1252,1228,1240,1216,1228,1205,1216,1193,1169,1181,1157,1169,1145,249],[1199,2068,2071,2095,2098,2095,2109,2112,2098,2111,2114,2100,2103,2089,2092,2078,2081,2093,2070,2082,2059,2071,2047,2060,2036,2049,2025,2038,2014,2026,2002,2014,1991,2002,1979,1955,1967,1943,1955,1931,1035],[1366,2235,2238,2262,2265,2262,2276,2279,2265,2278,2281,2267,2270,2256,2259,2245,2248,2260,2237,2249,2226,2238,2215,2227,2203,2216,2192,2205,2181,2194,2170,2182,2158,2171,2147,2160,2136,2148,2124,2136,2113,2124,2101,2077,2089,2065,2077,2053,1157],[1423,2292,2295,2319,2322,2319,2333,2336,2322,2335,2338,2324,2327,2313,2316,2302,2305,2317,2294,2306,2283,2295,2272,2284,2261,2273,2250,2262,2238,2251,2227,2240,2216,2229,2205,2217,2194,2206,2182,2195,2171,2183,2160,2171,2148,2159,2136,2147,2124,2135,2112,2089,2100,2077,2088,2064,1168]] 2462 2238,.b1 10 4 (-34) (-36) [9,19,49,69] [59,79,29,39] [[0,197,182,117,151,136,194,210,48],[0,198,1054,1251,1449,1840,2292,2276,2261],[31,16,0,16,32,80,96,123,108],[83,68,32,16,0,16,64,144,160]] [[60,232,216,147,163,152,229,245,0],[0,172,861,1034,1162,1580,1564,1677,1693],[16,0,0,16,32,58,55,39,23],[105,121,64,16,0,16,64,144,144]] [[0],[0,197,182,117,151,136,194,210,48],[0,198,1054,1251,1449,1840,2292,2489,2474,2458,2443,2428,2486,2502,2486,2471,2309],[31,229,1085,1282,1480,1871,2323,2520,2505,2490,2505,2521,2569,2585,2612,2597,2582,2566,2582,2609,2625,2610,2594,2579,2417],[114,312,1168,1365,1563,1954,2406,2603,2588,2573,2588,2604,2652,2668,2695,2680,2665,2650,2665,2713,2729,2756,2772,2757,2742,2726,2753,2769,2785,2770,2754,2739,2577]] [[0],[60,232,216,147,163,152,229,245,0],[60,232,921,1094,1266,1640,1812,1796,1909,1925,1909,1840,1856,1906,1922,1938,1693],[76,248,937,1110,1282,1656,1828,1812,1925,1941,1925,1925,1941,1967,1983,1980,1964,1948,1964,1980,1996,1993,1977,1961,1716],[181,353,1042,1215,1387,1761,1933,1949,2030,2046,2062,2046,2046,2072,2088,2104,2101,2085,2069,2085,2111,2127,2127,2124,2108,2108,2124,2140,2140,2137,2121,2105,1860]] 2650 2069,.b1 11 10 (-56) (-56) [10,21,32,43,54,65,76] [] [[0,1949,2017,2017,2017,2017,2017,1949,48],[0,156,156,156,156,129,156,156,88],[75,121,121,79,0,41,94,121,105],[148,148,4,148,83,148,0,148,148],[0,287,287,247,160,247,287,287,48],[40,40,0,0,0,0,0,40,40],[0,223,223,159,183,159,223,223,48]] [[11,1979,2028,2028,2028,2028,2028,1960,0],[28,77,77,0,77,77,77,77,9],[448,448,428,414,0,448,441,448,448],[194,83,49,194,86,158,0,165,194],[12,172,172,114,172,119,172,172,0],[0,40,0,0,0,0,0,40,40],[11,234,234,153,194,194,234,234,0]] [[0],[0,1949,2017,2017,2017,2017,2017,1949,48],[0,1949,2105,2173,2173,2173,2173,2173,2173,2173,2173,2173,2173,2173,2105,2037,136],[75,2024,2180,2248,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2294,2278,2210,2142,241],[223,2172,2328,2396,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2442,2426,2358,2290,389],[223,2172,2459,2615,2683,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2729,2713,2645,2577,2338,437],[263,2212,2499,2655,2723,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2769,2753,2685,2617,2378,477],[263,2212,2499,2722,2878,2946,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2976,2908,2840,2665,2426,525]] [[0],[11,1979,2028,2028,2028,2028,2028,1960,0],[39,2007,2056,2105,2105,2105,2105,2105,2105,2105,2105,2105,2105,2105,2037,1969,9],[487,2455,2504,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2553,2485,2417,457],[681,2649,2698,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2747,2679,2611,651],[693,2661,2821,2870,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2919,2851,2783,2611,651],[693,2661,2821,2870,2919,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2959,2891,2823,2651,691],[704,2672,2895,3055,3104,3153,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3193,3125,3057,2885,2651,691]] 2992 3193,.b1 13 12 (-48) (-48) [12,25,38,51,64,77] [] [[0,1893,1953,1953,1953,1953,1953,1893,48],[0,52,52,52,52,52,52,52,52],[1845,1845,1802,1715,1768,1677,1705,1845,0],[105,105,49,105,0,105,45,105,105],[0,192,192,128,144,144,192,192,48],[96,96,48,0,48,0,48,96,96]] [[11,1904,1964,1940,1964,1940,1964,1904,0],[24,24,24,24,24,0,24,0,24],[684,684,623,535,0,550,571,684,623],[126,126,46,126,126,126,0,41,126],[11,226,226,178,155,150,226,226,0],[144,144,96,48,0,48,96,144,144]] [[0],[0,1893,1953,1953,1953,1953,1953,1893,48],[0,1893,1953,2005,2005,2005,2005,2005,2005,2005,2005,2005,2005,2005,2005,1945,100],[1845,3738,3798,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3850,3790,1945,100],[1950,3843,3903,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3955,3895,2050,205],[1950,3843,4035,4095,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4147,4087,3943,2098,253],[2046,3939,4131,4191,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4243,4183,4039,2194,349]] [[0],[11,1904,1964,1940,1964,1940,1964,1904,0],[35,1928,1988,1988,1988,1988,1988,1988,1988,1988,1988,1964,1988,1964,1988,1928,24],[719,2612,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2648,2672,2648,2672,2612,2551,647],[845,2738,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2798,2774,2798,2738,2677,773],[856,2749,2964,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,3024,2964,2903,2677,773],[1000,2893,3108,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3168,3108,3047,2821,917]] 4243 3168,.b1 14 6 (-40) (-40) [13,27,41,55,69] [] [[0,163,139,75,117,87,151,163,49],[255,231,233,209,0,173,237,152,233],[402,378,335,356,0,352,356,368,380],[42,55,58,34,24,0,24,8,21],[3084,3060,2293,949,0,962,2213,3050,3062]] [[11,240,228,135,128,152,228,252,0],[318,342,334,202,0,306,330,259,346],[387,411,208,358,0,374,398,422,410],[37,32,20,8,0,24,48,44,32],[3043,3067,2223,911,0,977,2221,3079,3067]] [[0],[0,163,139,75,117,87,151,163,49],[255,418,394,396,372,348,406,418,394,396,372,324,388,400,384,396,282],[657,820,796,798,774,750,808,820,796,798,774,776,790,802,786,798,774,776,752,756,768,780,764,776,662],[699,862,875,878,854,856,850,863,875,878,854,856,832,845,857,860,853,856,832,834,811,823,835,838,831,834,810,804,789,801,785,797,683],[3783,3946,3959,3962,3938,3940,3934,3947,3959,3962,3938,3940,3916,3929,3941,3944,3937,3940,3916,3918,3895,3907,3919,3922,3915,3918,3894,3896,3873,3885,3897,3900,3893,3896,3872,3866,3851,3863,3847,3859,3745]] [[0],[11,240,228,135,128,152,228,252,0],[329,558,582,574,562,470,546,570,594,586,574,534,558,582,574,598,346],[716,945,969,993,985,973,933,957,981,1005,997,985,972,969,993,1016,1009,996,984,980,1004,996,1020,1008,756],[753,982,1006,1030,1025,1017,1005,994,1018,1042,1037,1029,1017,1006,1030,1053,1049,1041,1029,1017,1041,1064,1060,1053,1041,1028,1052,1048,1068,1064,1052,1040,788],[3796,4025,4049,4073,4097,4092,4084,4072,4061,4085,4109,4104,4096,4084,4073,4097,4121,4116,4108,4096,4085,4109,4132,4128,4120,4108,4096,4120,4143,4139,4132,4120,4108,4131,4127,4147,4143,4131,4119,4107,3855]] 3895 4085,.b1 16 8 (-40) (-24) [15,31,47,63] [79] [[57,25,30,32,0,32,10,33,65],[58,26,28,32,0,32,33,34,66],[57,25,27,32,0,32,32,33,65],[57,25,27,32,0,32,33,33,65]] [[67,35,22,0,22,31,22,9,41],[58,26,36,45,13,45,32,0,32],[58,26,13,26,13,22,13,0,32],[59,27,36,46,14,46,14,0,32]] [[0],[57,25,30,32,0,32,10,33,65],[115,83,88,90,58,90,90,91,123,91,96,98,66,98,98,99,131],[172,140,145,147,115,147,147,148,180,148,153,155,123,155,155,156,188,156,161,163,131,163,163,164,196],[229,197,202,204,172,204,205,205,237,205,210,212,180,212,213,213,245,213,218,220,188,220,221,221,253,221,226,228,196,228,229,229,261]] [[0],[67,35,22,0,22,31,22,9,41],[125,93,103,112,80,112,99,67,99,67,77,86,54,86,73,41,73],[183,151,161,170,138,170,157,125,157,125,135,144,112,144,131,99,131,99,109,118,86,118,105,73,105],[242,210,220,229,197,229,216,207,216,203,216,203,171,203,190,181,190,177,190,177,145,177,164,155,164,151,164,151,119,151,137,105,137]] 188 171,.b1 17 16 (-32) (-32) [16,33,50,67] [] [[0,2117,2281,2281,2281,2281,2281,2117,48],[0,164,164,164,164,164,149,164,45],[0,605,486,617,591,617,486,617,48],[79,79,15,79,15,64,0,15,79]] [[11,2128,2292,2292,2292,2292,2292,2128,0],[50,167,210,210,210,181,176,210,0],[12,616,598,616,602,616,598,616,0],[180,116,116,180,116,180,0,98,162]] [[0],[0,2117,2281,2281,2281,2281,2281,2117,48],[0,2117,2281,2445,2445,2445,2445,2445,2445,2445,2445,2445,2445,2445,2326,2162,93],[0,2117,2722,2886,3050,3050,3062,3062,3062,3062,3062,3062,3062,3062,3062,3062,3062,3062,3062,3062,3062,2943,2779,2210,141],[79,2196,2801,2965,3129,3129,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3141,3022,2858,2289,220]] [[0],[11,2128,2292,2292,2292,2292,2292,2128,0],[61,2178,2342,2459,2502,2502,2502,2502,2502,2502,2502,2502,2502,2502,2338,2128,0],[73,2190,2794,2958,3075,3118,3118,3118,3118,3118,3118,3118,3118,3118,3118,3118,3118,3118,3118,3118,3118,2954,2744,2128,0],[253,2370,2974,3138,3255,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3298,3280,3280,3280,3116,2906,2290,162]] 3141 3298,.b1 19 18 (-32) (-32) [18,37,56,75] [] [[0,1892,1939,1915,1934,1915,1939,1892,48],[72,65,76,60,19,0,89,69,84],[0,381,342,398,340,393,342,398,48],[87,67,91,72,0,67,45,84,96]] [[12,1904,1960,1936,1946,1936,1960,1904,0],[0,56,61,42,19,46,61,51,47],[12,397,336,392,351,397,336,392,0],[200,190,195,185,0,190,162,182,174]] [[0],[0,1892,1939,1915,1934,1915,1939,1892,48],[72,1964,2011,2004,2015,1999,2011,2004,2028,2008,2023,2004,2028,2008,2023,1976,132],[72,1964,2345,2392,2385,2409,2402,2413,2397,2409,2402,2426,2406,2421,2402,2426,2406,2421,2402,2426,2406,2421,2374,2024,180],[159,2051,2432,2479,2472,2496,2489,2500,2493,2504,2489,2513,2493,2517,2498,2513,2493,2517,2510,2522,2505,2517,2510,2522,2505,2517,2510,2522,2505,2517,2470,2120,276]] [[0],[12,1904,1960,1936,1946,1936,1960,1904,0],[12,1904,1960,2016,2021,2002,2007,2016,2021,2011,2007,2006,2021,2011,2007,1951,47],[24,1916,2301,2357,2413,2418,2408,2413,2413,2418,2408,2413,2413,2418,2408,2413,2403,2418,2408,2413,2403,2399,2343,1951,47],[224,2116,2501,2557,2613,2618,2608,2613,2613,2618,2608,2613,2613,2618,2608,2613,2603,2618,2608,2613,2603,2608,2608,2598,2603,2593,2595,2587,2581,2573,2517,2125,221]] 2493 2603,.b1 20 8 (-18) (-16) [19] [59,79,39] [[2560,2016,1536,1120,768,480,256,96,0]] [[2048,1568,1152,800,512,288,128,32,0]] [[0],[2560,2016,1536,1120,768,480,256,96,0]] [[0],[2048,1568,1152,800,512,288,128,32,0]] (-32) 0,.b2 18 6 2 0 230 17 53 [71,35] [(2,220),(6,221),(10,155),(16,170),(18,220),(26,230),(44,38),(45,145),(54,121),(64,77),(70,41),(75,102),(76,0),(77,161)] [(1,189),(2,117),(3,93),(4,117),(5,152),(6,176),(7,153),(17,109),(18,216),(27,96),(36,24),(45,0),(54,24),(71,106),(73,43),(79,58)],.b2 24 8 8 8 625 23 47 [71] [(1,241),(2,593),(3,497),(4,465),(5,497),(6,593),(7,753),(17,1137),(18,119),(27,32),(36,0),(45,32),(54,128),(73,647),(79,1073)] [(1,576),(2,522),(3,490),(4,522),(5,618),(6,753),(7,913),(17,1049),(18,32),(27,0),(36,32),(45,128),(54,288),(71,1472),(72,672)],.b2 28 12 0 0 142 27 55 [] [(6,102),(10,0),(16,102),(26,138),(44,92),(54,124),(62,92),(64,117),(70,168),(74,142),(75,190),(76,264),(77,120)] [(2,70),(6,0),(17,66),(18,50),(26,18),(27,98),(44,210),(45,52),(54,4),(71,190),(73,88),(74,40),(75,88),(76,232),(77,382),(79,190)],.b2 29 28 0 0 3728 28 57 [] [(21,2644),(22,2608),(23,2644),(29,2644),(33,2644),(36,11),(38,2608),(42,2608),(44,0),(47,2644),(51,2644),(57,2644),(58,2608),(59,2644),(76,59)] [(4,11),(13,1232),(20,1196),(24,1196),(36,11),(37,1232),(43,1232),(44,0),(56,1196),(60,1196),(67,1232)],.b2 31 30 0 0 3422 30 61 [] [(20,2348),(21,2468),(22,2416),(23,2468),(24,2348),(29,2468),(33,2468),(36,11),(38,2416),(42,2416),(44,0),(47,2468),(51,2468),(56,2348),(57,2468),(58,2416),(59,2468),(60,2348),(76,59)] [(4,11),(13,1120),(14,1062),(20,1068),(24,1068),(34,1074),(36,11),(37,1120),(43,1120),(44,0),(46,1074),(56,1068),(60,1068),(66,1074),(67,1120),(68,1074)],.b2 32 16 0 0 75 31 63 [] [(2,102),(3,38),(4,102),(5,68),(6,132),(10,22),(16,56),(26,75),(27,61),(35,27),(44,82),(45,52),(54,0),(62,8),(64,23),(70,6),(75,7),(77,38)] [(2,101),(3,37),(4,101),(5,68),(6,132),(10,18),(16,52),(26,75),(27,57),(35,23),(44,78),(45,48),(54,0),(62,7),(64,19),(70,2),(75,7),(77,37)],.b2 33 20 0 0 274 32 65 [] [(3,258),(4,658),(5,258),(10,0),(11,98),(15,98),(16,18),(19,80),(25,91),(27,240),(35,194),(44,274),(45,278),(55,118),(61,118),(64,38),(70,7),(75,247),(77,247)] [(1,347),(2,107),(3,27),(4,107),(5,27),(6,107),(7,316),(17,316),(18,236),(27,80),(36,0),(45,80),(54,160),(71,354),(73,335),(79,335)],.b2 34 16 0 0 121 33 67 [] [(4,4),(12,21),(14,55),(25,103),(34,39),(36,0),(44,39),(46,82),(52,54),(61,118),(65,103),(66,39),(69,137),(76,7)] [(2,0),(3,112),(4,113),(5,146),(6,82),(10,45),(16,82),(27,130),(35,103),(44,121),(45,146),(75,129),(77,163)],.b2 35 24 0 0 87 34 69 [] [(3,185),(4,115),(5,219),(6,0),(10,62),(16,81),(27,204),(36,115),(45,204),(64,101),(70,69)] [(1,113),(2,209),(3,497),(4,946),(5,466),(6,178),(7,0),(17,82),(18,209),(27,497),(36,965),(45,485),(54,197),(71,120),(72,197),(73,101),(79,120)],.b2 37 36 0 0 2687 36 73 [] [(13,1903),(20,1964),(23,1940),(24,1964),(36,11),(37,1903),(43,1903),(44,0),(47,1940),(51,1940),(56,1964),(59,1940),(60,1964),(67,1903),(76,59)] [(4,11),(13,784),(14,773),(20,684),(24,684),(36,11),(37,784),(43,784),(44,0),(46,786),(56,684),(60,684),(67,784),(68,786)],.b2 38 18 0 0 129 37 75 [] [(3,20),(4,92),(5,50),(11,164),(15,177),(19,159),(25,175),(27,93),(35,0),(44,106),(45,154),(55,158),(61,163),(65,172),(69,172),(75,25),(77,55)] [(2,29),(3,71),(4,146),(5,100),(6,29),(10,3),(16,29),(18,38),(26,43),(27,90),(44,47),(45,95),(54,26),(64,24),(70,0),(75,79),(77,109)],.b2 39 24 0 0 212 38 77 [] [(2,0),(3,288),(4,768),(5,307),(6,19),(10,0),(16,19),(18,0),(27,288),(44,211),(45,327),(54,39),(64,39),(70,7)] [(1,300),(2,396),(3,684),(4,1133),(5,653),(6,365),(7,269),(17,269),(18,384),(27,96),(36,0),(45,96),(54,384),(71,307),(72,384),(73,288),(79,307)],.b3 12 4 (-6) (-8) 3377 11 23 47 [59,71,35] [(6,84),(26,82),(35,128),(44,39),(53,70),(62,0),(64,98),(70,29),(74,52),(75,154),(76,84),(77,175)] [(1,1467),(2,935),(3,335),(4,0),(5,354),(6,790),(7,742),(17,678),(18,1426),(27,843),(36,471),(45,821),(54,1310),(73,1026),(79,519)] [(1,2843),(2,1695),(3,537),(4,0),(5,431),(6,1398),(7,2163),(17,2035),(18,2157),(27,1003),(36,458),(45,846),(54,1776),(71,1799),(72,2645)] [[-1,-1,-1,-1,-1,-1,-1,1551,1019,419,84,438,-1,826,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,762,-1,-1],[-1,-1,-1,-1,-1,-1,1510,-1,-1,1549,1017,417,82,436,872,824,-1],[-1,-1,-1,-1,-1,-1,927,-1,-1,1595,1063,463,128,482,918,870,760],[-1,-1,-1,-1,-1,-1,555,-1,1508,1506,974,374,39,393,829,781,806],[-1,-1,-1,-1,-1,-1,905,-1,1554,1537,1005,405,70,424,860,812,717],[-1,-1,-1,-1,-1,-1,1394,-1,1465,1467,935,335,0,354,790,742,748],[-1,-1,1565,1033,433,98,452,888,1496,964,364,29,383,819,771,-1,678],[-1,-1,-1,1519,1621,1551,1642,1110,1426,944,896,965,917,603,-1,707,-1],[-1,1524,-1,-1,-1,-1,-1,1455,1438,-1,730,832,762,853,-1,-1,-1],[-1,941,1478,1580,1510,1601,-1,872,1349,1108,-1,-1,-1,-1,-1,601,-1],[-1,569,895,997,927,1018,-1,500,1380,1154,-1,-1,-1,-1,-1,647,-1],[-1,919,523,625,555,646,-1,850,1310,1065,-1,-1,-1,-1,-1,558,-1],[-1,1408,873,975,905,996,-1,1339,-1,1096,-1,-1,-1,-1,-1,589,-1],[-1,-1,1362,1464,1394,1485,-1,-1,-1,1026,-1,-1,-1,-1,-1,519,-1],[-1,-1,1124,-1,-1,-1,-1,-1,1055,-1,-1,-1,-1,-1,548,-1,-1],[-1,-1,-1,1078,1180,1110,1201,-1,-1,571,673,603,694,-1,-1,-1,-1]],.b3 15 8 0 (-4) 883 14 44 74 [59,29] [(4,14),(11,0),(15,13),(25,13),(27,23),(36,14),(44,3),(45,24),(61,13),(65,13),(69,13),(75,22),(76,62)] [(6,429),(10,317),(16,274),(26,471),(27,302),(35,264),(44,0),(45,325),(54,426),(62,429),(64,418),(70,324),(74,429),(75,379),(76,273),(77,356)] [(2,477),(6,443),(16,268),(26,567),(27,312),(35,294),(44,0),(45,189),(54,472),(62,462),(70,243),(74,525),(75,305),(76,57),(77,343)] [[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,443,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,331,-1,-1,429,-1,-1,288,442,-1,-1,-1,-1],[-1,-1,-1,317,-1,-1,-1,330,-1,274,-1,-1,485,442,-1,-1,-1],[-1,-1,-1,-1,316,-1,452,-1,330,-1,471,-1,278,-1,484,-1,-1],[-1,340,302,-1,-1,-1,443,297,-1,-1,264,-1,14,-1,432,484,-1],[-1,331,-1,-1,339,-1,453,315,494,320,0,-1,-1,-1,13,277,-1],[-1,341,325,-1,440,-1,338,298,485,-1,-1,-1,443,442,-1,13,474],[316,-1,426,-1,-1,432,439,338,495,-1,429,338,442,-1,442,-1,267],[348,-1,-1,418,-1,-1,443,439,288,451,491,-1,-1,337,-1,484,-1],[449,-1,-1,-1,429,379,273,356,452,392,484,369,-1,-1,484,277,-1],[440,441,315,-1,-1,-1,315,347,443,442,392,493,533,-1,277,13,432],[450,432,452,402,364,379,-1,338,453,421,13,286,326,-1,13,327,-1],[-1,442,443,393,287,370,338,439,-1,-1,432,382,276,359,-1,442,-1],[-1,-1,453,403,387,380,439,-1,431,-1,442,-1,-1,-1,442,-1,-1],[-1,-1,-1,448,488,-1,-1,431,-1,442,392,451,491,337,-1,-1,-1],[-1,-1,-1,-1,442,480,286,369,442,392,346,386,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,451,491,441,378,418,-1,-1,-1,-1,-1,-1,-1]],.b3 21 12 0 0 1267 20 41 62 [] [(4,11),(11,21),(19,22),(27,12),(36,11),(44,0),(45,13),(65,34),(76,59),(77,45)] [(1,955),(2,907),(3,14),(4,0),(5,19),(6,658),(7,828),(17,878),(18,806),(27,39),(36,0),(45,40),(54,686),(71,932),(73,940),(79,944)] [(2,371),(6,360),(10,168),(16,221),(18,378),(26,402),(27,330),(44,301),(45,324),(54,372),(64,219),(70,222),(74,360),(75,312),(76,0),(77,226)] [[-1,-1,-1,-1,-1,966,918,25,-1,30,669,839,-1,-1,-1,-1,-1],[-1,-1,-1,976,928,35,21,40,679,849,-1,-1,889,-1,-1,-1,-1],[-1,-1,977,929,817,22,41,680,850,-1,899,-1,-1,-1,-1,-1,-1],[-1,967,919,26,50,31,670,840,-1,900,-1,-1,-1,-1,-1,-1,-1],[-1,966,918,25,11,30,669,839,890,955,907,14,0,19,658,828,-1],[818,968,920,27,51,32,671,841,889,-1,-1,-1,-1,-1,-1,-1,878],[817,22,61,-1,697,-1,-1,-1,891,-1,-1,-1,-1,-1,-1,-1,-1],[819,62,707,989,941,48,34,53,692,862,-1,-1,943,-1,-1,-1,-1],[52,708,-1,-1,-1,1014,1000,952,59,78,953,955,873,-1,-1,-1,-1],[698,-1,840,961,-1,-1,-1,-1,40,965,-1,-1,937,923,-1,-1,-1],[697,-1,962,-1,865,851,-1,-1,966,-1,-1,-1,-1,-1,-1,-1,-1],[699,952,34,-1,98,84,-1,956,943,-1,-1,-1,-1,-1,-1,-1,932],[-1,951,74,-1,59,45,-1,955,945,940,-1,-1,-1,-1,-1,944,-1],[-1,953,720,-1,99,85,-1,957,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,745,731,-1,-1,-1,-1,966,-1,-1,-1,-1,-1,-1],[-1,-1,-1,974,-1,-1,-1,-1,-1,978,-1,-1,991,977,-1,-1,-1],[-1,-1,-1,-1,-1,999,985,-1,-1,-1,-1,1003,989,-1,-1,-1,-1]],.b3 22 10 0 0 1585 21 43 65 [] [(4,106),(11,153),(12,113),(14,41),(15,166),(19,154),(25,166),(34,54),(36,0),(44,8),(46,80),(55,166),(61,166),(65,166),(69,166),(76,67)] [(2,166),(3,149),(4,179),(5,219),(10,145),(15,0),(16,82),(26,162),(35,122),(44,125),(45,169),(53,85),(62,125),(64,184),(70,71),(75,167),(77,237)] [(1,1374),(2,1243),(3,485),(4,0),(5,506),(6,1185),(7,1290),(17,1304),(18,1166),(27,480),(36,133),(45,460),(54,1142),(71,1309),(73,1349),(79,1365)] [[-1,-1,-1,-1,-1,-1,272,255,-1,325,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,319,302,332,372,332,315,345,385,-1,-1,-1,-1,-1],[-1,-1,-1,320,303,333,373,311,153,332,315,345,385,248,-1,-1,-1],[-1,-1,299,-1,-1,-1,-1,154,311,220,315,275,273,203,328,-1,-1],[-1,-1,166,149,179,219,-1,-1,199,316,275,235,231,227,288,328,-1],[-1,145,-1,246,275,259,299,82,-1,276,278,238,191,166,291,288,-1],[-1,-1,322,332,315,345,385,80,162,332,315,345,385,126,251,291,170],[-1,323,311,-1,332,315,345,385,332,315,345,385,-1,166,291,251,130],[-1,-1,-1,337,297,-1,233,350,246,343,184,-1,166,248,-1,328,-1],[169,-1,338,-1,-1,320,280,390,350,333,328,403,-1,-1,328,288,93],[-1,249,-1,-1,321,-1,391,-1,238,291,333,-1,403,-1,288,291,133],[-1,335,-1,-1,-1,-1,-1,335,-1,251,291,-1,291,-1,291,251,-1],[-1,-1,335,167,-1,237,335,-1,151,291,251,175,192,245,251,291,-1],[-1,-1,350,-1,247,-1,317,-1,350,-1,291,-1,152,-1,291,-1,-1],[-1,-1,-1,350,333,-1,403,350,-1,237,333,-1,403,237,-1,-1,-1],[-1,-1,-1,-1,-1,333,-1,403,-1,333,-1,403,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,234,-1,304,-1,-1,-1,-1,-1,-1,-1]],.b3 23 22 0 0 3640 22 45 68 [] [(4,11),(13,2072),(21,2204),(23,2204),(29,2204),(33,2204),(36,11),(37,2072),(38,2128),(42,2128),(43,2072),(44,0),(47,2204),(51,2204),(57,2204),(59,2204),(67,2072),(76,59)] [(4,11),(13,952),(14,917),(20,876),(24,876),(34,930),(36,11),(37,952),(43,952),(44,0),(46,930),(56,876),(60,876),(66,930),(67,952),(68,930),(76,59)] [(4,11),(13,560),(14,582),(34,594),(36,11),(37,560),(43,560),(44,0),(46,594),(66,594),(67,560),(68,594),(76,59)] [[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,2083,928,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,887,2215,-1,2989,887,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,2948,3156,3121,3156,3121,941,-1,-1,-1,-1,-1],[-1,-1,-1,-1,22,3080,3156,3121,-1,3080,3156,3121,11,-1,-1,-1,-1],[-1,-1,-1,-1,3080,3024,3080,3045,3080,-1,3134,3045,3134,917,-1,-1,-1],[-1,-1,887,2948,3156,3002,3156,3121,3004,3134,3156,3121,3156,3134,876,-1,-1],[-1,-1,2215,3156,3134,-1,3134,3156,3121,3156,3121,-1,3080,3156,3002,930,-1],[-1,2083,2139,3134,-1,3080,2139,3134,3024,3134,2128,3080,-1,3134,2128,2072,-1],[-1,941,3002,3156,3080,-1,3134,3156,3134,3156,3134,-1,3134,3156,2204,-1,-1],[-1,-1,887,3134,3156,3134,3156,3134,3004,3134,3156,3134,3156,2948,876,-1,-1],[-1,-1,-1,941,3134,3058,3134,3058,3080,3058,3080,3058,3080,930,-1,-1,-1],[-1,-1,-1,-1,70,3134,3156,3134,-1,3134,3156,3134,59,-1,-1,-1,-1],[-1,-1,-1,-1,-1,989,3134,3156,3134,3156,3134,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,935,3002,-1,3002,935,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,989,2131,989,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]],.b3 25 20 0 0 724 24 49 74 [] [(4,11),(13,448),(14,485),(34,498),(36,11),(43,448),(44,0),(46,498),(52,513),(66,498),(67,448),(68,498),(76,59)] [(2,242),(3,162),(4,4),(5,154),(6,154),(10,143),(16,122),(18,275),(26,247),(27,196),(44,0),(45,132),(54,120),(64,74),(70,3),(75,103),(77,95)] [(2,172),(6,173),(16,110),(26,80),(27,29),(35,0),(44,80),(45,152),(54,136),(62,143),(70,122),(74,113),(75,33),(76,83),(77,30)] [[-1,-1,-1,-1,-1,-1,253,173,-1,165,165,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,154,690,727,647,602,639,639,-1,-1,-1,-1,-1],[-1,-1,-1,-1,286,591,628,-1,-1,-1,-1,570,607,-1,-1,-1,-1],[-1,-1,-1,-1,723,760,-1,-1,-1,740,660,502,695,732,-1,-1,-1],[-1,-1,253,173,644,681,165,-1,641,690,610,452,602,602,620,-1,-1],[-1,154,-1,740,660,502,652,773,591,755,675,517,667,667,570,745,-1],[286,-1,641,-1,580,617,-1,723,656,-1,-1,-1,-1,-1,635,695,247],[207,773,-1,-1,568,740,690,788,660,745,652,652,-1,-1,-1,760,-1],[-1,694,-1,-1,641,591,641,709,63,213,620,570,620,-1,-1,448,-1],[143,-1,-1,773,723,773,-1,618,588,543,580,745,695,745,-1,513,-1],[131,630,-1,694,644,694,-1,645,572,-1,-1,-1,306,-1,501,-1,-1],[-1,618,-1,-1,255,-1,-1,633,522,74,601,498,593,498,451,3,-1],[-1,-1,572,630,580,630,-1,-1,587,-1,551,103,543,95,516,-1,-1],[-1,-1,-1,618,601,618,593,-1,-1,-1,616,-1,608,-1,-1,-1,-1],[-1,-1,-1,-1,572,522,572,-1,-1,-1,501,451,501,-1,-1,-1,-1],[-1,-1,-1,-1,-1,133,601,551,601,543,593,62,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,162,-1,154,-1,-1,-1,-1,-1,-1,-1]],.b3 26 12 0 0 3066 25 51 77 [] [(4,83),(11,138),(15,151),(19,139),(25,175),(27,1),(36,32),(44,21),(45,2),(55,151),(61,175),(65,151),(69,151),(75,0),(76,80),(77,58)] [(2,158),(3,110),(4,0),(5,144),(6,170),(10,27),(16,131),(26,131),(35,83),(44,93),(45,129),(53,45),(62,93),(64,66),(70,119),(75,127),(77,162)] [(1,2918),(2,2139),(3,869),(4,0),(5,922),(6,2112),(7,2834),(17,2848),(18,2162),(27,1464),(36,1021),(45,1445),(54,2063),(71,2853),(72,2747),(73,2893),(79,2890)] [[-1,-1,-1,-1,-1,-1,241,193,-1,227,253,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,296,248,138,282,309,261,151,295,321,-1,-1,-1,-1],[-1,-1,-1,297,249,139,283,309,-1,333,285,175,319,345,-1,-1,-1],[-1,-1,166,111,1,145,171,-1,270,-1,269,-1,166,-1,306,-1,-1],[-1,28,190,142,32,176,202,132,-1,270,221,131,176,165,234,306,-1],[-1,59,160,112,212,146,172,163,132,222,231,-1,128,-1,244,258,-1],[-1,29,267,309,261,151,295,321,163,333,285,175,319,345,196,268,152],[-1,268,178,-1,309,261,151,304,321,261,231,295,321,-1,306,220,104],[130,-1,-1,204,-1,158,238,217,168,282,250,228,-1,282,-1,306,-1],[161,-1,205,-1,27,265,85,300,258,278,282,313,189,-1,294,258,66],[-1,67,-1,-1,266,-1,301,120,125,244,302,131,337,189,234,268,114],[-1,280,-1,128,-1,163,-1,304,95,196,244,83,163,141,244,220,-1],[-1,68,280,159,-1,194,280,121,-1,244,196,148,173,183,196,268,-1],[-1,-1,217,129,209,187,-1,-1,270,-1,244,45,125,103,294,-1,-1],[-1,-1,-1,217,278,-1,313,217,-1,270,302,93,337,270,-1,-1,-1],[-1,-1,-1,-1,66,278,124,313,-1,278,119,313,177,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,207,185,242,-1,-1,-1,-1,-1,-1,-1]],.b3 27 18 0 0 1439 26 53 80 [] [(4,59),(11,3),(15,34),(19,32),(25,79),(27,62),(36,37),(44,72),(45,62),(55,12),(61,47),(65,0),(69,23),(75,95),(76,107),(77,177)] [(1,1269),(2,1105),(3,1060),(4,0),(5,1141),(6,1136),(7,1222),(17,1267),(18,1180),(27,1139),(36,1069),(45,1277),(54,1384),(71,1315),(73,1377),(79,1412)] [(4,61),(11,0),(15,36),(19,2),(25,47),(27,64),(36,39),(44,74),(45,64),(55,14),(61,47),(65,25),(69,49),(75,98),(76,109),(77,143)] [[-1,-1,-1,-1,-1,1328,1164,1119,-1,1200,1195,1281,-1,-1,-1,-1,-1],[-1,-1,-1,1272,1108,1063,3,1303,1139,1225,34,1175,1326,1256,-1,-1,-1],[-1,-1,1301,1137,1239,32,1173,1168,1348,1184,1270,79,1220,1215,1301,-1,-1],[-1,1331,1183,1122,1198,1203,1214,1284,-1,1299,-1,-1,-1,-1,-1,1346,-1],[-1,1306,1142,1097,1128,1178,1173,1259,1329,1341,1177,1132,72,1213,1208,1294,-1],[1242,1331,1167,1122,1336,1203,1198,1284,1304,-1,-1,-1,-1,-1,-1,-1,1339],[1217,1101,1281,1117,1443,12,1311,1148,1329,1152,1107,47,1188,1183,1269,-1,-1],[1242,1309,1387,1269,1105,1060,1418,1356,1211,1279,23,1164,1374,1245,-1,1314,-1],[1339,1416,-1,-1,1364,1436,1446,1463,1237,1248,1318,1471,1399,-1,1349,-1,-1],[1446,1151,1180,1380,-1,-1,1203,1411,1349,1415,-1,1362,1374,1446,-1,1394,-1],[1421,1081,1409,1275,1287,1357,1162,1116,1456,-1,-1,-1,-1,-1,1491,-1,-1],[1446,1439,1069,1234,1246,1316,1092,1474,1352,-1,-1,-1,-1,-1,-1,-1,1387],[-1,1414,1277,1164,1176,1246,1300,1449,1377,1449,-1,-1,-1,-1,-1,1484,-1],[-1,1439,1384,1372,1384,1454,1407,1474,-1,1327,-1,-1,-1,-1,-1,1362,-1],[-1,-1,1389,1479,1491,1561,-1,-1,1424,-1,1315,-1,-1,-1,1459,-1,-1],[-1,-1,-1,1377,-1,-1,-1,1400,-1,1412,-1,1410,1422,1492,-1,-1,-1],[-1,-1,-1,-1,1472,1484,1554,-1,-1,-1,1507,1519,1589,-1,-1,-1,-1]]]
set_option maxRecDepth 200000 in
private def k978_menus2 : List (List Nat) := [[],[],[],[],[],[3],[4],[5],[6],[7],[8],[3,27],[9],[4,10],[28],[5,11],[12],[3,6,15],[13],[7,14],[4,29],[8,30],[31],[3,5,16,27],[32],[9,33],[6,34],[4,10,17],[18],[],[19],[5,11,20],[8,21],[12,22],[4,23],[],[24],[13,25],[9,26],[],[],[3,4,10,29],[],[8,30],[6,28],[31],[],[3,5,11,16,27],[4],[7,32],[12],[9,33],[],[3,6,15,34],[8],[4,5,10,17],[13],[18],[],[],[],[19],[4,6,29],[5,11,20],[9],[3,8,21,30],[],[12,22],[31],[4,7,10,23],[],[],[],[24],[28,32],[13,25],[4,8],[3,9,26,33],[],[],[6,34]]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s1 : checkS1 k978_pins 4096 7364 k978_rows1 k978_cols1 k978_forbMs k978_domMs k978_bands1 k978_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_gap1 : (decide (sumI k978_rows1 + sumI k978_cols1 + sumElem (fun b => b.mX + b.mY) k978_bands1 - 4096 * (4 * (298864 + 1)) ≤ 7364)) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_dm : checkDomMasks k978_domL k978_domMs = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_domL : k978_domL.length = 81 := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2_nb : checkS2NoBands k978_pins 1 k978_rows2 k978_cols2 k978_domL k978_bands2 k978_menus2 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2_b0 : (k978_bands2.take 15).all (fun b => b.verify k978_pins k978_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2_b1 : ((k978_bands2.drop 15).take 12).all (fun b => b.verify k978_pins k978_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2_b2 : (((k978_bands2.drop 15).drop 12).take 2).all (fun b => b.verify k978_pins k978_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2_b3 : ((((k978_bands2.drop 15).drop 12).drop 2).take 2).all (fun b => b.verify k978_pins k978_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2_b4 : (((((k978_bands2.drop 15).drop 12).drop 2).drop 2).take 2).all (fun b => b.verify k978_pins k978_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2_b5 : (((((k978_bands2.drop 15).drop 12).drop 2).drop 2).drop 2).all (fun b => b.verify k978_pins k978_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_s2 : checkS2 k978_pins 1 k978_rows2 k978_cols2 k978_domL k978_bands2 k978_menus2 = true :=
  checkS2_of_parts k978_ok_s2_nb (list_all_of_take_drop 15 _ k978_ok_s2_b0 (list_all_of_take_drop 12 _ k978_ok_s2_b1 (list_all_of_take_drop 2 _ k978_ok_s2_b2 (list_all_of_take_drop 2 _ k978_ok_s2_b3 (list_all_of_take_drop 2 _ k978_ok_s2_b4 k978_ok_s2_b5)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem k978_ok_tot2 : (decide (sumI k978_rows2 + sumI k978_cols2 + sumElem BandAny.margin k978_bands2 < 1 * (4 * (298864 + 1)))) = true := by rfl

private theorem k978_kill (q : Bij81) (ob : ObeysPins k978_pins q.f)
    (hforb : ∀ i,i < 81 → (nthD k978_forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (298864 + 1) :=
  kill_by_S1S2 k978_ok_s1 (of_decide_eq_true k978_ok_gap1) k978_ok_dm k978_ok_domL k978_ok_s2
    (of_decide_eq_true k978_ok_tot2) (by decide) (by decide) q ob hforb

private theorem empty_forb (q : Bij81) :
    ∀ i, i < 81 → (nthD (List.replicate 81 0) i 0).testBit (q.f i) = false := by
  intro i _
  have h0 : ∀ (n k : Nat), nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

private theorem single_forb (k0 : Nat) (mask : Nat) (ms : List Nat)
    (hspec : ∀ i, i < 81 → nthD ms i 0 = if i == k0 then mask else 0)
    (q : Bij81) (h : mask.testBit (q.f k0) = false) :
    ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
  intro i hi
  rw [hspec i hi]
  by_cases heq : i = k0
  · subst heq; simp [h]
  · simp [beq_false_of_ne heq]

private theorem testBit_eq_false_of_ne (m : Nat) (bs : List Nat)
    (hmask : ∀ s, s < 81 → m.testBit s = true → s ∈ bs)
    {s : Nat} (hs : s < 81) (hnot : s ∉ bs) : m.testBit s = false := by
  cases h : m.testBit s with
  | false => rfl
  | true => exact absurd (hmask s hs h) hnot

private theorem obeys_3 (q : Bij81) (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8) :
    ObeysPins [(59, 0), (71, 80), (79, 8)] q.f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

private theorem obeys_5 (q : Bij81) {p35 p39 : Nat}
    (h35 : q.f 35 = p35) (h39 : q.f 39 = p39)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8) :
    ObeysPins [(35, p35), (39, p39), (59, 0), (71, 80), (79, 8)] q.f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem obeys_6 (q : Bij81) {p29 p35 p39 : Nat}
    (h29 : q.f 29 = p29) (h35 : q.f 35 = p35) (h39 : q.f 39 = p39)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8) :
    ObeysPins [(29, p29), (35, p35), (39, p39), (59, 0), (71, 80), (79, 8)] q.f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

set_option maxRecDepth 200000 in
private theorem c36_forb_spec :
    ∀ i, i < 81 → nthD c36_forbMs i 0 = if i == 35 then 514 else 0 := by decide

private theorem c36_mask_spec :
    ∀ s, s < 81 → (514 : Nat).testBit s = true → s ∈ [1, 9] := by decide

set_option maxRecDepth 200000 in
private theorem c30_forb_spec :
    ∀ i, i < 81 → nthD c30_forbMs i 0 = if i == 29 then ((1 <<< 62) ||| (1 <<< 71) ||| (1 <<< 78) ||| (1 <<< 79)) else 0 := by decide

private theorem c30_mask_spec :
    ∀ s, s < 81 → (((1 <<< 62) ||| (1 <<< 71) ||| (1 <<< 78) ||| (1 <<< 79)) : Nat).testBit s = true → s ∈ [62, 71, 78, 79] := by decide

set_option maxRecDepth 200000 in
private theorem c40a_forb_spec :
    ∀ i, i < 81 → nthD c40a_forbMs i 0 = if i == 39 then ((1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 73) ||| (1 <<< 74)) else 0 := by decide

private theorem c40a_mask_spec :
    ∀ s, s < 81 → (((1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 73) ||| (1 <<< 74)) : Nat).testBit s = true → s ∈ [63, 72, 73, 74] := by decide

private theorem forb_zero (ms : List Nat) (h : ms = List.replicate 81 0) (q : Bij81) :
    ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
  rw [h]; exact empty_forb q

set_option maxRecDepth 200000 in
private theorem c40b_pins_check (q : Bij81) (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (h35 : q.f 35 = 1 ∨ q.f 35 = 9)
    (h29 : q.f 29 = 62 ∨ q.f 29 = 71 ∨ q.f 29 = 78 ∨ q.f 29 = 79)
    (h39 : q.f 39 = 74) :
    scoreLHS q.f < 4 * (298864 + 1) := by
  have hforb_mk : ∀ (ms : List Nat),
      (∀ i, i < 81 → nthD ms i 0 = if i == 29 then nthD ms 29 0 else 0) →
      ((nthD ms 29 0).testBit 62 = false ∧ (nthD ms 29 0).testBit 71 = false ∧
       (nthD ms 29 0).testBit 78 = false ∧ (nthD ms 29 0).testBit 79 = false) →
      ∀ i, i < 81 → (nthD ms i 0).testBit (q.f i) = false := by
    intro ms hsp h29f i hi
    rw [hsp i hi]
    by_cases h2 : i = 29
    · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
      rcases h29 with h | h | h | h <;> rw [h]
      · exact h29f.1
      · exact h29f.2.1
      · exact h29f.2.2.1
      · exact h29f.2.2.2
    · simp [beq_false_of_ne h2]
  rcases h35 with h1 | h9
  · exact c40b1_kill q (obeys_5 q h1 h39 h59 h71 h79) (hforb_mk c40b1_forbMs (by decide) (by decide))
  · exact c40b9_kill q (obeys_5 q h9 h39 h59 h71 h79) (hforb_mk c40b9_forbMs (by decide) (by decide))

private theorem H4_to_22frames (q : Bij81)
    (h59 : q.f 59 = 0) (h71 : q.f 71 = 80) (h79 : q.f 79 = 8)
    (hgt : 4 * (298864 + 1) ≤ scoreLHS q.f) :
    (q.f 35 = 1 ∨ q.f 35 = 9) ∧
    (q.f 29 = 62 ∨ q.f 29 = 71 ∨ q.f 29 = 78 ∨ q.f 29 = 79) ∧
    (q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73) ∧
    ¬(q.f 29 = 78 ∧ q.f 39 = 63) := by
  have ob3 := obeys_3 q h59 h71 h79
  have h35 : q.f 35 = 1 ∨ q.f 35 = 9 := Classical.byContradiction fun hnot => by
    have hmem : q.f 35 ∉ ([1, 9] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hf := single_forb 35 514 c36_forbMs c36_forb_spec q
      (testBit_eq_false_of_ne 514 [1, 9] c36_mask_spec (q.flt 35 (by decide)) hmem)
    have hlt := c36_kill q ob3 hf; omega
  have h29_4 : q.f 29 = 62 ∨ q.f 29 = 71 ∨ q.f 29 = 78 ∨ q.f 29 = 79 := Classical.byContradiction fun hnot => by
    have hmem : q.f 29 ∉ ([62, 71, 78, 79] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hf := single_forb 29 ((1 <<< 62) ||| (1 <<< 71) ||| (1 <<< 78) ||| (1 <<< 79))
      c30_forbMs c30_forb_spec q
      (testBit_eq_false_of_ne _ [62, 71, 78, 79] c30_mask_spec (q.flt 29 (by decide)) hmem)
    have hlt := c30_kill q ob3 hf; omega
  have h39_4 : q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73 ∨ q.f 39 = 74 := Classical.byContradiction fun hnot => by
    have hmem : q.f 39 ∉ ([63, 72, 73, 74] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnot
    have hf := single_forb 39 ((1 <<< 63) ||| (1 <<< 72) ||| (1 <<< 73) ||| (1 <<< 74))
      c40a_forbMs c40a_forb_spec q
      (testBit_eq_false_of_ne _ [63, 72, 73, 74] c40a_mask_spec (q.flt 39 (by decide)) hmem)
    have hlt := c40a_kill q ob3 hf; omega
  have h39 : q.f 39 = 63 ∨ q.f 39 = 72 ∨ q.f 39 = 73 := by
    rcases h39_4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso; have hlt := c40b_pins_check q h59 h71 h79 h35 h29_4 h; omega
  have hnot7863 : ¬(q.f 29 = 78 ∧ q.f 39 = 63) := by
    rintro ⟨h78, h63⟩
    rcases h35 with h1 | h9
    · have := k178_kill q (obeys_6 q h78 h1 h63 h59 h71 h79) (forb_zero _ rfl q); omega
    · have := k978_kill q (obeys_6 q h78 h9 h63 h59 h71 h79) (forb_zero _ rfl q); omega
  exact ⟨h35, h29_4, h39, hnot7863⟩

def H1 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (8,8) → q 79 = (0,8) →
    (q 35 = (0,1) ∨ q 35 = (1,0)) →
    (q 29 = (7,8) ∨ q 29 = (8,7)) →
    (q 39 = (7,0) ∨ q 39 = (8,0) ∨ q 39 = (8,1)) →
    score q ≤ 298864

def H2 : Prop :=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val+1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (8,8) → q 79 = (0,8) →
    (q 35 = (0,1) ∨ q 35 = (1,0)) →
    (q 29 = (6,8) ∨ q 29 = (8,6)) →
    (q 39 = (7,0) ∨ q 39 = (8,0) ∨ q 39 = (8,1)) →
    ¬(q 29 = (8,6) ∧ q 39 = (7,0)) →
    score q ≤ 298864

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1.H4 := by
  intro h1 h2 q h59 h71 h79
  by_contra hlt
  push Not at hlt
  have hscore := four_val_eq_scoreLHS q
  have hgt : 4 * (298864 + 1) ≤ scoreLHS (toBij81 q).f := by omega
  have hb59 : (toBij81 q).f 59 = 0 := by simpa [h59] using toBij81_apply q 59
  have hb71 : (toBij81 q).f 71 = 80 := by simpa [h71] using toBij81_apply q 71
  have hb79 : (toBij81 q).f 79 = 8 := by simpa [h79] using toBij81_apply q 79
  obtain ⟨h35, h29, h39, hnot7863⟩ := H4_to_22frames (toBij81 q) hb59 hb71 hb79 hgt
  have decode : ∀ (i : Fin 81) (r c : Fin 9), (toBij81 q).f i.val = 9 * r.val + c.val → q i = (r, c) := by
    intro i r c heq
    have h1' := toBij81_apply q i; rw [heq] at h1'
    have hlt1 := (q i).2.isLt; have hlt2 := c.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have q35 : q 35 = (0, 1) ∨ q 35 = (1, 0) :=
    h35.imp (decode 35 (0 : Fin 9) (1 : Fin 9)) (decode 35 (1 : Fin 9) (0 : Fin 9))
  have q39 : q 39 = (7, 0) ∨ q 39 = (8, 0) ∨ q 39 = (8, 1) := by
    rcases h39 with h | h | h
    · exact Or.inl (decode 39 7 0 h)
    · exact Or.inr (Or.inl (decode 39 8 0 h))
    · exact Or.inr (Or.inr (decode 39 8 1 h))
  rcases h29 with h62 | h71' | h78 | h79'
  · have hle := h2 q h59 h71 h79 q35 (Or.inl (decode 29 6 8 h62)) q39 (by intro ⟨hc, _⟩; rw [decode 29 6 8 h62] at hc; exact absurd hc (by decide))
    dsimp only at hle; omega
  · have hle := h1 q h59 h71 h79 q35 (Or.inl (decode 29 7 8 h71')) q39; dsimp only at hle; omega
  · have hnot' : ¬(q 29 = (8, 6) ∧ q 39 = (7, 0)) := by
      rintro ⟨_, hq39⟩
      exact hnot7863 ⟨h78, by simpa [hq39] using toBij81_apply q 39⟩
    have hle := h2 q h59 h71 h79 q35 (Or.inr (decode 29 8 6 h78)) q39 hnot'; dsimp only at hle; omega
  · have hle := h1 q h59 h71 h79 q35 (Or.inr (decode 29 8 7 h79')) q39; dsimp only at hle; omega

end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H4_R1
