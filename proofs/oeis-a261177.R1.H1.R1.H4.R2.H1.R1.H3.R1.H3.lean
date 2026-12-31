import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1

namespace H3R1H3
open scoped BigOperators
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

private def h3_f1_pins : List (Nat × Nat) := [(19,62),(23,18),(29,71),(35,72),(39,80),(47,79),(59,0),(71,8),(79,9)]
private def h3_f1_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h3_f1_rows1 : List Int := [60752851,63374291,64324563,66930900,65143763,68397864,65307603,68455017,63736425,73560355,49050371,80239769,50024298,74009659,80039556,80481506,46423374,89413276,50071136,94699520,79058254,74926600,47501161,107806720,70111537,76074603,80196790,90680191,42520425,144588800,44388201,88288267,79882534,73682209,84683284,192413696,49318504,76946829,81596923,189267968,60752851,99944416,60752851,83695935,93073277,63037374,60752851,151142400,65307603,89483926,67674703,85933998,60752851,96729776,73593815,97525435,70814313,60165538,60752851,235405312,60752851,61672866,92693451,89070020,73961475,100448446,60752851,83460146,68542398,102459993,60752851,225968128,60752851,66194850,94320734,87455868,73891383,102452778,60752851,164249600,80351637]
private def h3_f1_cols1 : List Int := [0,25675852,-345785,-13890561,-17976333,-13830149,-161487,26138067,0,0,-9222319,-29560117,-39897300,-42993876,-39897300,-29499705,-9131701,26162282,0,-29566107,-45828308,-53265363,-55444435,-53265363,-45828308,-29475490,-15479,-13890561,-39897300,-53265363,-58098643,-59425747,-58098643,-53265363,-39897300,-13552232,-17970177,-42993876,-55444435,-59425747,-60752851,-59425747,-55444435,-42993876,-17631848,-13878325,-39897300,-53265363,-58098643,-59425747,-58098643,-53265363,-39897300,-13372114,-127708,-29547882,-45828308,-53265363,-55444435,-53265363,-45828308,-29457264,0,26089048,-9178124,-29523666,-39897300,-42993876,-39897300,-29463255,-9087507,0,0,25910603,-184298,-13799176,-17877204,-13738764,0,0,0]
set_option maxRecDepth 200000 in
private def h3_f1_bands1 : List Band1 := [⟨6,8192,(-54),(-58),[5,11,17,41,53,65,77],[59,71,35,29,47,23],[[99129,2125431,1669896,2121537,1924929,2121537,1921036,2125431,0],[0,607497,825665,1795891,1861427,2140060,1480259,2136167,1935665],[826231,826231,822337,635278,0,577588,826231,826231,834018],[4329256,4329256,3706998,1264247,0,1319020,3659331,4333149,4337043],[2879229,2879229,2428586,0,2846461,2846461,2850355,2883123,2887016],[4135857,4135857,3689618,1154256,0,1204699,3732506,4139750,4143644],[4343314,4343314,3644043,983040,0,1051708,3668707,4347207,4351101]],[[338328,2309740,2170285,2305846,2170285,2305846,2175504,2311065,0],[0,759565,1436192,2877758,3334922,4128066,3873334,4601107,4736669],[743188,737226,743188,591411,0,523368,747867,750476,747867],[4386305,4392267,3663297,1095646,0,1399591,3757747,4393593,4399555],[4122321,4128283,3631952,1217776,0,1114667,4126999,4132961,4135571],[4089312,4082808,3553709,948632,0,1269561,3666474,4096599,4090096],[4440908,4443517,3652274,984627,0,940647,3541653,4448195,4450805]],[[0],[99129,2125431,1669896,2121537,1924929,2121537,1921036,2125431,0],[99129,2125431,2732928,2951096,3921322,3986858,4265491,3982964,4261598,4064989,4261597,4061096,4265491,4057203,4261598,4061096,1935665],[925360,2951662,3559159,3777327,4747553,4813089,5091722,5091722,5087829,5087829,5087828,5087828,5091722,5091722,5099509,5087829,5095616,5087828,5095615,5091722,5099509,5087829,5095616,4895114,2769683],[5254616,7280918,7888415,8106583,9076809,9142345,9420978,9420978,9420978,9417085,9417085,9417084,9420978,9424871,9428765,9428765,9424872,9424872,9424871,9424871,9428765,9432658,9436552,9428765,9432659,9428764,9432658,9432658,9436552,9428765,9432659,9232157,7106726],[8133845,10160147,10767644,10985812,11956038,12021574,12300207,12300207,12300207,12300207,12296314,12296314,12300207,12304101,12307994,12307994,12307994,12304101,12304101,12304101,12307994,12311888,12315781,12315781,12311888,12311888,12311887,12311888,12315781,12319675,12323568,12315782,12319675,12315781,12319674,12319675,12323568,12315782,12319675,12119173,9993742],[12269702,14296004,14903501,15121669,16091895,16157431,16436064,16436064,16436064,16436064,16436064,16432171,16436064,16439958,16443851,16443851,16443851,16443851,16439958,16439958,16443851,16447745,16451638,16451638,16451638,16447745,16447745,16447745,16451638,16455532,16459425,16459425,16455532,16455532,16455531,16455532,16459425,16463319,16467212,16459426,16463319,16459425,16463318,16463319,16467212,16459426,16463319,16262817,14137386],[16613016,18639318,19246815,19464983,20435209,20500745,20779378,20779378,20779378,20779378,20779378,20779378,20779378,20783272,20787165,20787165,20787165,20787165,20787165,20783272,20787165,20791059,20794952,20794952,20794952,20794952,20791059,20791059,20794952,20798846,20802739,20802739,20802739,20798846,20798846,20798846,20802739,20806633,20810526,20810526,20806633,20806633,20806632,20806633,20810526,20814420,20818313,20810527,20814420,20810526,20814419,20814420,20818313,20810527,20814420,20613918,18488487]],[[0],[338328,2309740,2170285,2305846,2170285,2305846,2175504,2311065,0],[338328,2309740,3069305,3745932,5187498,5644662,6437806,6298351,6910847,7046409,6906954,7042515,6906954,7042515,6912173,7047734,4736669],[1081516,3052928,3812493,4489120,5930686,6387850,7180994,7175032,7654035,7789597,7783635,7789597,7779741,7785703,7779741,7794276,7796885,7794276,7792991,7790382,7792991,7795601,7798210,7795601,5484536],[5467821,7439233,8198798,8875425,10316991,10774155,11567299,11573261,12040340,12175902,12181864,12175902,12181864,12172008,12177970,12180581,12186543,12189152,12186543,12189152,12182649,12185258,12187869,12193831,12196440,12193831,12192546,12189937,12192546,12195156,12197765,12195156,9884091],[9590142,11561554,12321119,12997746,14439312,14896476,15689620,15695582,16162661,16298223,16304185,16310147,16304185,16310147,16300291,16306253,16308864,16314826,16317435,16314826,16317435,16310932,16313542,16319504,16322114,16324723,16322114,16324723,16318220,16320830,16326792,16329402,16332011,16329402,16328117,16325508,16328117,16330727,16333336,16330727,14019662],[13679454,15650866,16410431,17087058,18528624,18985788,19778932,19784894,20251973,20387535,20393497,20399459,20393497,20399459,20392955,20395565,20398176,20404138,20406747,20404138,20406747,20400244,20402854,20408816,20411426,20414035,20411426,20414035,20407532,20410142,20416104,20418714,20421323,20418714,20421322,20414820,20417429,20423391,20426001,20428610,20426001,20424716,20422107,20424716,20427326,20429935,20427326,20420823,18109758],[18120362,20091774,20851339,21527966,22969532,23426696,24219840,24225802,24692881,24828443,24834405,24840367,24842976,24840367,24842976,24836473,24839084,24845046,24847655,24850264,24847655,24850264,24843762,24849724,24852334,24854943,24857552,24854943,24857552,24851050,24857012,24859622,24862231,24864840,24862231,24864840,24858337,24864299,24866909,24869519,24872128,24869519,24872127,24865625,24871586,24874196,24876806,24879415,24876806,24875521,24872912,24875521,24878131,24880740,24878131,24871628,22560563]],20791059,24851050⟩,⟨8,16384,(-42),(-34),[7,15,31,55,63],[71,79,39,47,23],[[99129,2064384,1866656,2064384,1867776,2064384,1866656,2064384,0],[85615,85615,54276,85615,85615,58257,85615,0,85615],[512053,426438,225938,512053,0,512053,160402,426438,512053],[197123,20770,197123,197123,131587,131587,197123,0,197123],[65536,65536,65536,65536,0,65536,0,65536,65536]],[[338328,2309740,1852108,2309740,2113132,2309740,1852108,2309740,0],[93139,0,93139,53849,93139,53849,59519,113368,93139],[406676,406676,210602,426905,0,426905,210602,426905,426905],[2987459,2967230,2987459,1068251,0,1243343,2987459,2713529,2987459],[45307,45307,45307,65536,0,65536,45307,65536,65536]],[[0],[99129,2064384,1866656,2064384,1867776,2064384,1866656,2064384,0],[184744,2149999,2149999,2149999,2149999,2149999,2149999,2149999,2149999,2149999,2149999,2149999,2122641,2149999,2064384,2149999,85615],[696797,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2662052,2576437,2662052,597668],[893920,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2859175,2773560,2859175,794791],[959456,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,2924711,860327]],[[0],[338328,2309740,1852108,2309740,2113132,2309740,1852108,2309740,0],[431467,2402879,2309740,2402879,2363589,2402879,2363589,2402879,2423108,2402879,2423108,2402879,2423108,2402879,2423108,2402879,93139],[838143,2809555,2809555,2809555,2829784,2809555,2829784,2809555,2829784,2829784,2829784,2850013,2829784,2850013,2829784,2850013,2850013,2850013,2850013,2850013,2850013,2850013,2850013,2829784,520044],[3825602,5797014,5797014,5797014,5817243,5797014,5817243,5797014,5817243,5817243,5817243,5837472,5817243,5837472,5817243,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5837472,5817243,3507503],[3870909,5842321,5842321,5842321,5862550,5862550,5862550,5882779,5862550,5882779,5862550,5882779,5882779,5882779,5903008,5882779,5903008,5882779,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5903008,5882779,3573039]],2924711,5882779⟩,⟨9,24576,(-56),(-56),[8,17,26,44,53,62,80],[71,35],[[99128,3440640,3311030,3440640,3440640,3440640,3417989,3440640,0],[129609,0,106959,106959,106959,106959,116019,106959,111489],[239183,109574,78208,225593,230123,153376,0,206369,221063],[1373170,833565,1368640,754286,0,839733,1359580,888499,1355050],[4104211,4095151,4099681,4090621,0,1075254,3377254,4013874,4086091],[1002974,840432,998444,641326,0,633377,989384,891080,984854],[184111,85807,78207,170521,175051,98304,0,72217,165991]],[[338328,3685996,3553461,3685996,3685996,3685996,3553461,3685996,0],[119464,42631,119464,74407,74407,74407,119464,74407,0],[387203,154846,0,387203,387203,387203,0,342145,387203],[1355049,1278216,1355049,694933,0,669257,1355049,1268313,1355049],[481661,507364,409060,411886,507364,507364,0,507364,507364],[984854,266764,984854,493108,0,588464,956324,358707,984854],[287428,0,189124,287428,287428,287428,189124,189124,287428]],[[0],[99128,3440640,3311030,3440640,3440640,3440640,3417989,3440640,0],[228737,3570249,3440640,3570249,3570249,3570249,3547599,3570249,3547599,3556659,3556659,3556659,3552129,3556659,3547599,3552129,111489],[467920,3809432,3679823,3809432,3809432,3809432,3795842,3809432,3800372,3800372,3795842,3800372,3791312,3795842,3786782,3791312,3782252,3786782,3777722,3782252,3773192,3777722,3768662,3773192,332552],[1841090,5182602,5052993,5182602,5182602,5182602,5178072,5182602,5173542,5178072,5169012,5173542,5164482,5169012,5159952,5164482,5155422,5159952,5150892,5155422,5146362,5150892,5141832,5146362,5137302,5141832,5132772,5137302,5128242,5132772,5123712,5128242,1687602],[5945301,9286813,9277753,9286813,9286813,9286813,9282283,9286813,9277753,9282283,9273223,9277753,9268693,9273223,9264163,9268693,9259633,9264163,9255103,9259633,9250573,9255103,9246043,9250573,9241513,9246043,9236983,9241513,9232453,9236983,9227923,9232453,9223393,9227923,9218863,9223393,9214333,9218863,9209803,9214333,5773693],[6948275,10289787,10280727,10289787,10289787,10289787,10285257,10289787,10280727,10285257,10276197,10280727,10271667,10276197,10267137,10271667,10262607,10267137,10258077,10262607,10253547,10258077,10249017,10253547,10244487,10249017,10239957,10244487,10235427,10239957,10230897,10235427,10226367,10230897,10221837,10226367,10217307,10221837,10212777,10217307,10208247,10212777,10203717,10208247,10199187,10203717,10194657,10199187,6758547],[7132386,10473898,10464838,10473898,10473898,10473898,10469368,10473898,10464838,10469368,10460308,10464838,10455778,10460308,10451248,10455778,10446718,10451248,10442188,10446718,10437658,10442188,10433128,10437658,10428598,10433128,10424068,10428598,10419538,10424068,10415008,10419538,10410478,10415008,10405948,10410478,10401418,10405948,10396888,10401418,10392358,10396888,10387828,10392358,10383298,10387828,10378768,10383298,10374238,10378768,10369708,10374238,10365178,10369708,10360648,10365178,6924538]],[[0],[338328,3685996,3553461,3685996,3685996,3685996,3553461,3685996,0],[457792,3805460,3728627,3805460,3805460,3805460,3805460,3805460,3760403,3805460,3805460,3805460,3760403,3805460,3760403,3685996,0],[844995,4192663,4115830,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4192663,4147606,4192663,4147606,4073199,387203],[2200044,5547712,5470879,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5547712,5502655,5547712,5502655,5428248,1742252],[2681705,6029373,6055076,6029373,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6055076,6010019,5935612,2249616],[3666559,7014227,7039930,7014227,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,7039930,6994873,6920466,3234470],[3953987,7301655,7327358,7301655,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7327358,7282301,7207894,3521898]],10419538,7327358⟩,⟨10,16384,(-20),(-16),[9,49,69],[59,79,29,39,19],[[99129,956517,956742,712569,956742,712569,938517,920066,0],[757485,757710,537102,702776,0,708661,311004,731636,666100],[655360,589824,262144,65536,0,65536,262144,563750,563975]],[[338328,1268274,1262509,970159,1202098,970159,1202098,1177657,0],[432254,407813,150461,407813,0,347402,341637,347464,413000],[256317,262144,65536,0,65536,171527,105991,171527,237063]],[[0],[99129,956517,956742,712569,956742,712569,938517,920066,0],[856614,1714002,1714227,1714452,1714227,1714452,1696002,1696227,1688153,1688378,1622842,1688378,1628727,1670153,1651702,1586166,666100],[1511974,2369362,2369587,2369812,2369587,2369812,2351362,2351587,2343513,2343738,2278202,2343738,2284087,2325513,2307062,2260202,2252128,2252353,2252128,2252353,2233903,2234128,2215677,2150141,1230075]],[[0],[338328,1268274,1262509,970159,1202098,970159,1202098,1177657,0],[770582,1700528,1694763,1670322,1676087,1670322,1634352,1609911,1615738,1681274,1675509,1549562,1615098,1549562,1615098,1590657,413000],[1026899,1956845,1962672,1956907,1932466,1938231,1932466,1896496,1872055,1937591,1943418,1937653,1913150,1907385,1871415,1877242,1852801,1918337,1912572,1786625,1852161,1786625,1852161,1827720,650063]],2278202,1872055⟩,⟨11,40960,(-56),(-56),[10,21,32,43,54,65,76],[],[[99128,7798784,8159232,8174335,8165222,8174335,8159232,7798784,0],[0,291671,282558,56822,264333,56822,264333,255220,80990],[345255,464551,410259,254400,0,249909,399778,428100,253871],[1113124,711599,213864,1085786,905457,1085786,0,847523,1058448],[99129,936290,927177,781308,398994,781308,908952,899839,0],[209403,200290,36450,27338,18225,9112,0,163840,154727],[99128,807779,798667,554493,625714,554493,780442,771329,0]],[[338328,8044140,8410579,8425681,8410579,8425681,8410579,8044140,0],[0,500067,484964,217555,424553,217555,424553,409450,43012],[346843,465571,420262,263732,0,203320,352621,374953,8515],[1079345,787499,154092,1034036,1007424,1003830,0,727088,958522],[338328,838396,823293,629247,644350,629247,762881,747779,0],[239354,224251,60411,15102,0,15102,148737,133634,118531],[338328,1095322,1080219,787869,871070,855968,1019808,1004705,0]],[[0],[99128,7798784,8159232,8174335,8165222,8174335,8159232,7798784,0],[99128,7798784,8159232,8450903,8466006,8456893,8466006,8456893,8441790,8438668,8429555,8438668,8429555,8414452,8240222,7879774,80990],[444383,8144039,8504487,8796158,8915454,8930557,8921444,8930557,8921444,8906341,8903219,8894106,8903219,8894106,8884993,8869890,8866768,8857655,8866768,8857655,8842552,8668323,8494093,8133645,334861],[1557507,9257163,9617611,9909282,10028578,10043681,10034568,10043681,10034568,10019465,10016343,10007230,10016343,10007230,9998117,9989005,9979892,9989005,9979892,9970779,9961667,9952554,9943441,9952554,9943441,9928338,9925216,9916103,9901000,9726771,9552541,9192093,1393309],[1656636,9356292,10193453,10553901,10845572,10964868,10979971,10970858,10979971,10970858,10961745,10952633,10943520,10952633,10943520,10934407,10925295,10916182,10925295,10916182,10907069,10897957,10888844,10897957,10888844,10879731,10870619,10861506,10852393,10861506,10852393,10843280,10834168,10825055,10815942,10800839,10626610,10452380,10091932,9192093,1393309],[1866039,9565695,10402856,10763304,11054975,11174271,11189374,11180261,11189374,11180261,11171148,11162036,11152923,11162036,11152923,11143811,11134698,11125585,11134698,11125585,11116473,11107360,11098247,11107360,11098247,11089135,11080022,11070909,11061797,11070909,11061797,11052684,11043571,11034459,11025346,11016233,11025346,11016233,11007120,10998008,10988895,10979782,10970669,10955566,10781337,10607107,10246659,9346820,1548036],[1965167,9664823,10501984,11210635,11571083,11862754,11982050,11997153,11988041,11997153,11988041,11978928,11969816,11960703,11969816,11960703,11951590,11942478,11933365,11942478,11933365,11924253,11915140,11906027,11915140,11906027,11896915,11887802,11878689,11887802,11878689,11869577,11860464,11851351,11842239,11851351,11842239,11833126,11824013,11814901,11805788,11796675,11805788,11796675,11787562,11778450,11769337,11760224,11751111,11741998,11726895,11552666,11378436,11017988,10246659,9346820,1548036]],[[0],[338328,8044140,8410579,8425681,8410579,8425681,8410579,8044140,0],[338328,8044140,8544207,8910646,8925748,8910646,8925748,8910646,8895543,8850234,8835132,8850234,8835132,8820029,8453591,8087152,43012],[685171,8390983,8891050,9257489,9376217,9391319,9376217,9391319,9376217,9361114,9315805,9300703,9315805,9300703,9285600,9270496,9225187,9210085,9225187,9210085,9194982,8828544,8462106,8095667,51527],[1764516,9470328,9970395,10336834,10455562,10470664,10455562,10470664,10455562,10440459,10425355,10410253,10395150,10380048,10364945,10349841,10334739,10319636,10304533,10289430,10274327,10259225,10244122,10229018,10213915,10198812,10183709,10168607,10153504,9787066,9420628,9054189,1010049],[2102844,9808656,10308724,10808791,11175230,11293958,11309060,11293958,11309060,11293958,11278855,11263752,11248649,11233546,11218444,11203341,11188238,11173135,11158032,11142929,11127827,11112724,11097621,11082518,11067415,11052312,11037209,11022106,11007004,10991901,10976797,10961694,10946591,10931488,10916386,10901283,10534845,10168407,9801968,9054189,1010049],[2342198,10048010,10548078,11048145,11414584,11533312,11548414,11533312,11548414,11533312,11518209,11503106,11488003,11472900,11457798,11442695,11427592,11412489,11397386,11382283,11367181,11352078,11336975,11321872,11306769,11291666,11276564,11261461,11246358,11231255,11216152,11201049,11185946,11170843,11155741,11140638,11125535,11110432,11095328,11080225,11065123,11050020,11034917,11019814,10653376,10286938,9920499,9172720,1128580],[2680526,10386338,11143332,11643400,12143467,12509906,12628634,12643736,12628634,12643736,12628634,12613531,12598428,12583325,12568222,12553120,12538017,12522914,12507811,12492708,12477606,12462503,12447400,12432297,12417194,12402091,12386989,12371886,12356783,12341680,12326577,12311474,12296372,12281269,12266166,12251063,12235960,12220857,12205754,12190651,12175549,12160446,12145343,12130240,12115137,12100033,12084931,12069828,12054725,12039622,12024519,11658081,11291643,10925204,10177425,9172720,1128580]],11878689,12356783⟩,⟨12,16384,(-12),(-18),[11],[59,71,35,47,23],[[2359296,1638400,1048576,589824,262144,65536,0,65536,262144]],[[5242880,4128768,3145728,2293760,1572864,983040,524288,196608,0]],[[0],[2359296,1638400,1048576,589824,262144,65536,0,65536,262144]],[[0],[5242880,4128768,3145728,2293760,1572864,983040,524288,196608,0]],0,(-65536)⟩,⟨13,49152,(-48),(-48),[12,25,38,51,64,77],[],[[99129,7569408,7803341,7720140,7715583,7720140,7803341,7569408,0],[378993,510361,505805,0,496692,5990,505805,501248,496692],[831753,905842,633092,456438,0,479285,442075,896729,775450],[983532,0,458389,969863,838791,978975,253638,126811,965306],[99128,770455,765899,521725,555622,551065,747673,734004,0],[1389925,1385369,786432,196608,0,196608,786432,1376256,1371700]],[[338328,7814764,8054687,7971485,7960939,7971485,8054687,7814764,0],[0,161998,151451,68250,119452,15158,98359,87813,66360],[844246,1084169,637564,468931,0,424952,469697,1009984,522350],[707021,653569,144979,664475,539559,643382,0,611383,600836],[338328,1057998,1047451,755101,800978,790432,987040,967380,0],[1078677,1068131,478307,196608,0,196608,786432,983040,972493]],[[0],[99129,7569408,7803341,7720140,7715583,7720140,7803341,7569408,0],[478122,7948401,8182334,8313702,8309146,8225945,8300033,8313702,8309146,8304589,8300033,8225945,8309146,8304589,8300033,8066100,496692],[1309875,8780154,9014087,9145455,9219544,9214988,9131787,9205875,9219544,9214988,9210431,9205875,9140899,9214988,9210431,9205875,9201318,9196762,9122674,9205875,9201318,9196762,9075483,8841550,1272142],[2293407,9763686,9997619,10128987,10203076,10198520,10115319,10189407,10203076,10198520,10193963,10189407,10184851,10198520,10193963,10189407,10184851,10180294,10193963,10189407,10184850,10180294,10175738,10171181,10184850,10180293,10175737,10171181,10166624,10162068,10040789,9806856,2237448],[2392535,9862814,10534141,10768074,10899442,10973531,10968975,10964419,10959862,10973531,10968975,10964419,10959862,10955306,10968975,10964419,10959862,10955306,10950750,10964418,10959862,10955306,10950749,10946193,10941637,10955305,10950749,10946192,10941636,10937080,10932523,10927967,10923410,10918854,10914297,10909741,10896072,10774793,10540860,9806856,2237448],[3782460,11252739,11924066,12157999,12289367,12363456,12358900,12354344,12349788,12363456,12358900,12354344,12349788,12345231,12358900,12354344,12349788,12345231,12340675,12354343,12349787,12345231,12340675,12336119,12331562,12345230,12340674,12336118,12331562,12327006,12322449,12317893,12331561,12327005,12322449,12317892,12313336,12308780,12304223,12299667,12295110,12290554,12285997,12281441,12267772,12146493,11912560,11178556,3609148]],[[0],[338328,7814764,8054687,7971485,7960939,7971485,8054687,7814764,0],[338328,7814764,8054687,8216685,8206138,8122937,8174139,8216685,8206138,8142500,8174139,8069845,8153046,8142500,8121047,7881124,66360],[1182574,8659010,8898933,9138856,9300854,9290307,9207106,9258308,9300854,9290307,9226669,9258308,9154014,9237215,9226669,9216122,9152484,9184123,9079829,9163030,9152484,9131031,8891108,8403474,588710],[1889595,9366031,9605954,9845877,10007875,9997328,9943876,9965329,10007875,9997328,9943876,9965329,9954782,9944236,9933690,9923143,9901690,9891144,9880597,9870051,9859505,9838052,9827505,9816959,9806412,9795866,9774413,9763867,9753320,9731867,9491944,9004310,1189546],[2227923,9704359,10424029,10663952,10903875,11065873,11055326,11044779,11023327,11065873,11055326,11044779,11023327,11012780,11002234,10991688,10981141,10970594,10949142,10938595,10928049,10917503,10906956,10885503,10874957,10864410,10853864,10843317,10821865,10811318,10800771,10782906,10763246,10750907,10740360,10720700,10699247,10459324,9971690,9004310,1189546],[3306600,10783036,11502706,11742629,11982552,12144550,12134004,12123457,12112910,12144550,12134004,12123457,12112910,12091458,12080911,12070365,12059819,12049272,12038725,12017273,12006726,11996180,11985634,11975087,11953634,11943088,11932541,11921995,11911448,11889996,11879449,11868902,11851037,11836904,11826357,11815810,11794358,11783811,11773264,11755399,11735739,11723400,11712853,11693193,11671740,11431817,10944183,9976803,2162039]],12331562,11953634⟩,⟨14,24576,(-40),(-40),[13,27,41,55,69],[],[[99129,802350,704046,459873,507438,459873,685821,765899,0],[405199,189603,208591,110287,0,47566,127644,207723,306027],[405199,306895,208591,110287,0,47566,127644,225948,306027],[3729382,3631078,3532774,1310720,0,1313535,3451827,3531906,3630210],[8151956,8053652,5442718,1921077,0,1921077,5324508,7954480,8052784]],[[338328,1071666,967372,675022,752793,675022,906961,981049,0],[937289,699818,722710,329268,0,480144,656308,634311,614122],[355069,429158,312883,208589,98304,0,74089,148177,222266],[453373,337098,238794,98304,0,74089,172393,246481,130207],[8422176,8496265,5669646,1999403,0,1827876,5505304,8215285,8289373]],[[0],[99129,802350,704046,459873,507438,459873,685821,765899,0],[504328,1207549,1109245,1010941,912637,865072,1091020,1171098,1010073,1108377,1010073,765900,813465,893544,991848,1071926,306027],[909527,1612748,1514444,1416140,1317836,1270271,1496219,1576297,1477993,1513576,1415272,1316968,1218664,1316968,1397047,1477125,1378821,1414404,1316100,1071927,1119492,1217796,1297875,1377953,612054],[4638909,5342130,5243826,5145522,5047218,4999653,5225601,5305679,5207375,5242958,5144654,5046350,4948046,5046350,5126429,5206507,5108203,5143786,5045482,4947178,4848874,4947178,5027257,5107335,5009031,5044614,4946310,4702137,4749702,4848006,4928085,5008163,4242264],[12790865,13494086,13395782,13297478,13199174,13151609,13377557,13457635,13359331,13394914,13296610,13198306,13100002,13198306,13278385,13358463,13260159,13295742,13197438,13099134,13000830,13099134,13179213,13259291,13160987,13196570,13098266,12999962,12901658,12999962,13080041,13160119,13061815,13097398,12999094,12754921,12802486,12900790,12980869,13060947,12295048]],[[0],[338328,1071666,967372,675022,752793,675022,906961,981049,0],[1275617,2008955,1904661,1794376,1690082,1612311,1844250,1918338,1705977,1703759,1581494,1387105,1563269,1637357,1615360,1595171,614122],[1630686,2364024,2438113,2333819,2223534,2119240,2199319,2273408,2347496,2231221,2132917,2016642,1918339,1992427,2066516,2140604,2024329,1926025,1803760,1711446,1785535,1859623,1837626,1817437,836388],[2084059,2817397,2891486,2787192,2676907,2572613,2652692,2726781,2800869,2684594,2586290,2470015,2371712,2445801,2519889,2593977,2477703,2379398,2263124,2164820,2238909,2312997,2387085,2270811,2172506,2056232,1957928,2032016,2106104,2084107,2063918,1947644,966595],[10506235,11239573,11313662,11387751,11283457,11173172,11074868,11148957,11223046,11297134,11180859,11082555,10966280,10867977,10942066,11016154,11090242,10973968,10875663,10759389,10661086,10735174,10809262,10883350,10767076,10668771,10552497,10454194,10528282,10602370,10676458,10560184,10461879,10345605,10247301,10321389,10395477,10373480,10353291,10237017,9255968]],13000830,10661086⟩,⟨15,32768,(-26),(-24),[14,44,74],[59,29],[[366530,172780,145847,12235,176075,0,131838,136329,267401],[365764,234692,228754,97682,131072,0,131072,135564,222398],[1332128,1101884,1234446,491520,0,479285,1097435,1057689,1188761]],[[406962,285793,252870,60411,222664,0,192458,195176,68634],[218971,211786,188765,62224,34673,27488,4467,131072,0],[1281734,773505,1246998,493107,0,853782,1092968,1069947,1062762]],[[0],[366530,172780,145847,12235,176075,0,131838,136329,267401],[732294,601222,595284,464212,541839,410767,497602,502094,633165,502093,496155,365083,398473,267402,398473,402965,489799],[2064422,1933350,1966740,1835668,1873967,1742895,1829730,1834222,1965293,1834221,1867611,1736539,1730601,1599530,1730601,1735093,1821927,1690854,1724245,1553844,1587234,1500400,1587234,1591726,1678560]],[[0],[406962,285793,252870,60411,222664,0,192458,195176,68634],[625933,618748,595727,474558,441635,434450,411429,538034,416865,383942,257400,353736,222664,323530,326248,199706,68634],[1907667,1900482,1877461,1865746,1842725,1721556,1718901,1819768,1698599,1785032,1663863,1635470,1504398,1631002,1607982,1600796,1573246,1446704,1423683,1416498,1419216,1396195,1389010,1262468,1131396]],1599530,1504398⟩,⟨16,32768,(-22),(-26),[15,31,63],[79,47],[[212979,81907,49564,17220,148292,32343,0,131072,113851],[230201,197857,66785,34441,17221,148293,17221,0,131072],[261295,228951,97879,65536,0,179387,48315,31094,162166]],[[338329,311833,149022,189603,279798,129192,122230,107849,0],[338328,207256,180760,189603,58531,148725,17653,26496,0],[338328,207256,180760,189603,58531,148725,17653,26496,0]],[[0],[212979,81907,49564,17220,148292,32343,0,131072,113851],[443180,410836,279765,247421,378493,361272,230201,361273,344052,311708,180636,148293,279365,262144,131072,262144,244923],[704475,672131,639787,508716,639788,622567,590223,622568,605347,573003,540659,409588,540660,523439,491095,523439,506218,473874,441531,310459,441531,424310,293238,424310,407089]],[[0],[338329,311833,149022,189603,279798,129192,122230,107849,0],[676657,650161,519089,527932,618126,487054,460558,469401,338329,428523,297452,306294,279798,148726,134345,107849,0],[1014985,988489,857417,866260,956454,825382,798886,807729,676657,766851,659004,644622,618126,487055,577248,469401,455019,428523,332790,306294,279798,160841,134345,107849,0]],409588,487055⟩,⟨17,65536,(-32),(-32),[16,33,50,67],[],[[99128,8486912,9225473,9249561,9219355,9249561,9225473,8486912,0],[62678,490488,472518,490488,466400,496606,466400,490488,0],[99129,2293760,1737697,2287642,2123802,2287642,1737697,2293760,0],[588624,447508,0,564536,539808,558418,296274,439764,533690]],[[338328,8732268,9470829,9494918,9464712,9494918,9470829,8732268,0],[247711,747478,777684,747478,723390,753595,723390,747478,0],[338328,2539116,2499237,2532998,2369158,2532998,2499237,2539116,0],[340526,262144,54294,316438,286232,262144,0,262144,92815]],[[0],[99128,8486912,9225473,9249561,9219355,9249561,9225473,8486912,0],[161806,8549590,9288151,9715961,9740049,9722079,9740049,9722079,9746167,9715961,9746167,9722079,9740049,9715961,9225473,8486912,0],[260935,8648719,10843350,11581911,12009721,12033809,12015839,12033809,12015839,12039927,12009721,12039927,12015839,12033809,12015839,12039927,12009721,12039927,12015839,12033809,12009721,11519233,10780672,8486912,0],[849559,9237343,11431974,12170535,12598345,12622433,12604463,12622433,12604463,12628551,12598345,12628551,12604463,12622433,12604463,12628551,12598345,12628551,12604463,12622433,12604463,12580375,12598345,12574257,12592227,12573617,12549529,12567499,12543411,12052923,11314362,9020602,533690]],[[0],[338328,8732268,9470829,9494918,9464712,9494918,9470829,8732268,0],[586039,8979979,9718540,10218307,10248513,10272602,10242396,10272602,10248513,10218308,10248513,10224424,10242396,10218307,9479746,8732268,0],[924367,9318307,11519095,12257656,12757423,12787629,12811718,12781512,12811718,12787629,12805600,12787629,12811718,12781512,12811718,12787629,12757424,12787629,12763540,12781512,12757423,12018862,11271384,8732268,0],[1264893,9658833,11859621,12598182,13097949,13128155,13152244,13122038,13152244,13128156,13146126,13128156,13152244,13122038,13152244,13128156,13097950,13128156,13104067,13122038,13104067,13079978,13097950,13073861,13049773,13025684,13043656,13019567,12850238,12111677,11364199,8825083,92815]],12598345,13097950⟩,⟨18,24576,(-16),(-16),[17,53],[71,35],[[151153,249457,347761,446065,589824,491520,196608,98304,0],[589824,491520,196608,98304,0,98304,242063,340367,438671]],[[135643,233947,385584,483888,582192,491520,196608,98304,0],[582192,483888,188976,90672,0,98304,196608,294912,446549]],[[0],[151153,249457,347761,446065,589824,491520,196608,98304,0],[740977,839281,937585,1035889,1179648,1081344,983040,688128,589824,688128,831887,930191,1028495,930191,635279,536975,438671]],[[0],[135643,233947,385584,483888,582192,491520,196608,98304,0],[717835,816139,967776,1066080,1164384,1073712,975408,680496,582192,680496,832133,930437,1028741,938069,643157,544853,446549]],589824,582192⟩,⟨19,73728,(-32),(-32),[18,37,56,75],[],[[99129,7569408,7785911,7702710,7668744,7702710,7785911,7569408,0],[289692,315914,289692,0,289692,5990,289692,323658,289692],[99129,1376256,1219527,1376256,1081344,1376256,1201301,1376256,0],[243490,277456,243490,271466,0,277456,43639,277456,251234]],[[338329,7814764,8025277,7942076,7914100,7942076,8025277,7814764,0],[83201,111177,83201,0,83201,0,83201,111177,75179],[338328,1621612,1458892,1621612,1326700,1621612,1398481,1621612,0],[123887,151863,123887,151863,123887,151863,0,151863,123887]],[[0],[99129,7569408,7785911,7702710,7668744,7702710,7785911,7569408,0],[388821,7859100,8075603,8101825,8075603,7992402,8075603,8101825,8075603,8109569,8075603,7992402,8075603,8109569,8075603,7859100,289692],[487950,7958229,9235356,9451859,9478081,9451859,9478081,9451859,9478081,9451859,9485825,9451859,9485825,9451859,9485825,9451859,9485825,9451859,9485825,9451859,9485825,9451859,9235356,7859100,289692],[731440,8201719,9478846,9695349,9729315,9755537,9729315,9755537,9729315,9755537,9729315,9763281,9729315,9763281,9729315,9763281,9729315,9763281,9737059,9763281,9737059,9763281,9737059,9763281,9737059,9763281,9737059,9763281,9737059,9703093,9486590,8110334,540926]],[[0],[338329,7814764,8025277,7942076,7914100,7942076,8025277,7814764,0],[421530,7897965,8108478,8136454,8108478,8025277,8108478,8136454,8108478,8136454,8108478,8025277,8108478,8136454,8100456,7889943,75179],[759858,8236293,9519577,9730090,9758066,9730090,9758066,9730090,9758066,9730090,9758066,9730090,9758066,9730090,9758066,9730090,9758066,9730090,9758066,9730090,9758066,9722068,9511555,7889943,75179],[883745,8360180,9643464,9853977,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9909929,9881953,9845955,9635442,8013830,199066]],9729315,9881953⟩,⟨20,32768,(-2),0,[],[59,79,39,19],[],[],[[0]],[[0]],(-131072),0⟩,⟨21,49152,(-24),(-24),[20,41,62],[],[[790775,685581,407173,210565,208843,0,358648,649131,691646],[628734,581932,200894,4286,2564,0,196608,487090,485368],[626170,624448,243410,46802,0,42516,239124,529606,482804]],[[831208,634600,295386,214593,255432,0,234974,519466,492880],[575776,591920,252705,171912,0,16144,212752,409360,450199],[575776,616616,393216,196608,0,40840,237448,434056,450200]],[[0],[790775,685581,407173,210565,208843,0,358648,649131,691646],[1419509,1372707,1267513,989105,837577,790775,987383,1277865,1320380,1273578,892541,695933,694211,845739,1136221,1178736,1177014],[2045679,2043957,1997155,1891961,1613553,1462025,1658633,1949115,1946550,1944828,1898026,1516989,1320381,1516989,1807471,1849986,1803184,1801462,1420424,1223817,1375345,1665827,1708342,1706620,1659818]],[[0],[831208,634600,295386,214593,255432,0,234974,519466,492880],[1406984,1423128,1226520,1003120,831208,847352,1043960,1240568,1281407,1084800,745585,664792,705631,732218,928826,969665,943079],[1982760,2023600,2039744,1843136,1619736,1447824,1644432,1841040,1857184,1898023,1701416,1478016,1281408,1478016,1674624,1715463,1731607,1559695,1336295,1139687,1166274,1362882,1403721,1419865,1393279]],1320381,1281408⟩,⟨22,40960,(-24),(-24),[21,43,65],[],[[559004,542726,378886,163840,0,163840,378886,542726,378886],[579434,507798,343958,180118,163840,0,163840,327680,542725],[579435,364389,200549,36709,20431,0,163840,327680,399316]],[[713069,549229,385389,163840,0,163840,385389,549229,331729],[713069,491520,327680,163840,0,133634,297474,461314,327680],[579435,713069,549229,381341,163840,0,163840,327680,549229]],[[0],[559004,542726,378886,163840,0,163840,378886,542726,378886],[1138438,1122160,1050524,886684,722844,743274,958320,1122160,1101729,1085451,921611,706566,542726,706566,921611,1085451,921611],[1717873,1701595,1629959,1466119,1302279,1322709,1537755,1701595,1681164,1664886,1501046,1286001,1122161,1286001,1501046,1664886,1501046,1484767,1320927,1105882,1085451,1249291,1413131,1484767,1320927]],[[0],[713069,549229,385389,163840,0,163840,385389,549229,331729],[1426138,1262298,1098458,876909,713069,876909,1098458,1262298,1044798,876909,713069,549229,682863,846703,1010543,876909,659409],[2005573,2139207,1975367,1811527,1647687,1479799,1677893,1841733,1975367,1811527,1647687,1426139,1262298,1426138,1647687,1811527,1594027,1426138,1262298,1098458,1232092,1395932,1559772,1426138,1208638]],1122161,1262299⟩,⟨23,90112,(-24),(-24),[22,45,68],[],[[99129,8257536,8753236,8807850,8665855,8807850,8753236,8257536,0],[99129,3670016,3528021,3582635,3615403,3582635,3528021,3670016,0],[99129,2064384,1703936,1977003,1780395,1977003,1703936,2064384,0]],[[338329,8502892,8998593,9053206,8911211,9053206,8998593,8502892,0],[338328,3915372,3773377,3827990,3860758,3827990,3773377,3915372,0],[338328,2309740,2167745,2222359,2025751,2222359,1949292,2309740,0]],[[0],[99129,8257536,8753236,8807850,8665855,8807850,8753236,8257536,0],[198258,8356665,11927552,12423252,12477866,12335871,12477866,12423253,12390485,12423253,12477866,12335871,12477866,12423252,11927552,8257536,0],[297387,8455794,12026681,13991936,14487636,14542250,14400255,14542250,14487637,14454869,14487637,14542250,14400256,14542250,14487637,14454869,14487637,14542250,14400255,14542250,14487636,13991936,11927552,8257536,0]],[[0],[338329,8502892,8998593,9053206,8911211,9053206,8998593,8502892,0],[676657,8841220,12418264,12913965,12968578,12826583,12968578,12913965,12881196,12913965,12968578,12826583,12968578,12913965,12418264,8502892,0],[1014985,9179548,12756592,14728004,15223705,15278318,15136324,15278318,15223705,15190937,15223705,15278318,15136324,15278318,15223705,15190937,15223705,15278318,15136324,15278318,15223705,14728004,12418264,8502892,0]],14400256,15136324⟩,⟨24,32768,(-4),6,[],[71,47,23],[],[],[[0]],[[0]],(-524288),(-1179648)⟩,⟨25,81920,(-24),(-24),[24,49,74],[],[[99129,1605632,1277952,1521976,1259832,1521976,1277952,1605632,0],[345800,101776,262144,18120,262144,0,262144,83656,345800],[673480,411336,655360,327680,0,327680,655360,411336,655360]],[[338328,1881256,1506308,1767332,1505188,1767332,1523308,1850988,0],[405742,161718,375474,47794,3011,47794,0,131450,86668],[748766,793549,748766,421086,93406,0,718498,474474,718498]],[[0],[99129,1605632,1277952,1521976,1259832,1521976,1277952,1605632,0],[444929,1951432,1707408,1867776,1623752,1867776,1623752,1951432,1707408,1951432,1623752,1867776,1605632,1867776,1689288,1951432,345800],[1118409,2624912,2380888,2606792,2362768,2541256,2297232,2624912,2380888,2624912,2362768,2606792,2279112,2606792,2362768,2624912,2362768,2606792,2279112,2523136,2344648,2606792,2362768,2606792,1001160]],[[0],[338328,1881256,1506308,1767332,1505188,1767332,1523308,1850988,0],[744070,2286998,2042974,2256730,1929050,2173074,1929050,2256730,2012706,2226462,1898782,1854000,1898782,1854000,1982438,1937656,86668],[1492836,3035764,3080547,3035764,3050279,3005496,2966623,3005496,3050279,3005496,3020011,2975228,2647549,2975228,2731204,2975228,2731205,2944960,2617280,2572498,2700936,2656154,2700936,2656154,805166]],2279112,2647549⟩,⟨26,49152,(-24),(-24),[25,51,77],[],[[1152052,955444,365620,169012,0,150786,347394,928106,935224],[1035980,983040,393216,196608,0,34715,231323,812034,962821],[1152052,983040,393216,196608,0,150787,347395,928106,962821]],[[1429859,1233251,643427,7319,282210,0,636107,1216819,1025170],[1147649,983040,393216,196608,0,157290,353898,934609,774960],[1223926,1376256,786432,196608,0,196608,421062,1010886,1168176]],[[0],[1152052,955444,365620,169012,0,150786,347394,928106,935224],[2188032,2135092,1938484,1348660,1152052,1186767,1383375,1964086,2114873,1918265,1328441,1131833,962821,1159429,1740140,1890927,1898045],[3340084,3287144,3118132,2921524,2331700,2338819,2535427,3116138,3266925,3097913,2901305,2311481,2114873,2311481,2892192,3042979,3077694,2881086,2291262,2094654,2087535,2668246,2819033,2853748,2860866]],[[0],[1429859,1233251,643427,7319,282210,0,636107,1216819,1025170],[2577508,2412899,2216291,1626467,1429859,1587149,1783757,2364468,2204819,2008211,1418387,1221778,1374109,1570717,2151428,1991779,1800130],[3801434,3953764,3789155,3592547,3002723,2811075,3007683,3588394,3745684,3581075,3384467,2794643,2598035,2794643,3375354,3532644,3372995,3176387,2586563,2389954,2581603,3162314,3319604,3159955,2968306]],2114873,2598035⟩,⟨27,73728,(-24),(-24),[26,53,80],[],[[689278,655486,294912,0,93774,59982,354894,522240,616014],[595504,689278,328704,33792,0,93774,261120,556032,522240],[689278,335282,294912,0,93774,59982,354894,312422,616014]],[[763280,598408,355323,60411,164872,0,294912,320492,424952],[598408,702869,407957,164872,0,104460,130040,424952,260080],[763280,598408,355323,60411,164872,0,294912,318667,424952]],[[0],[689278,655486,294912,0,93774,59982,354894,522240,616014],[1284782,1378556,1344764,984190,689278,783052,950398,1245310,1211518,1305292,944718,649806,616014,910926,1078272,1172046,1138254],[1974060,2067834,2034042,1680046,1639676,1472330,1639676,1934588,1900796,1994570,1960778,1600204,1305292,1600204,1767550,1861324,1827532,1921306,1560732,1265820,1433166,1526940,1694286,1788060,1754268]],[[0],[763280,598408,355323,60411,164872,0,294912,320492,424952],[1361688,1466149,1301277,1058192,763280,867741,893320,1188232,1023361,1127821,832909,589824,424952,719864,745444,849904,685032],[2124968,2229429,2064557,1899685,1656600,1631021,1656600,1951512,1786641,1891101,1726229,1483144,1188233,1483144,1508724,1613184,1448313,1552773,1257861,1014776,1040356,1144816,1170396,1274856,1109984]],1305292,1188233⟩,⟨28,49152,(-16),(-16),[27,55],[],[[114602,311210,590655,414001,0,464487,445503,248895,52287],[538368,341760,145152,126168,322776,176654,0,196608,476053]],[[15162,211770,501164,697772,501164,486484,383268,186660,0],[697772,511112,314504,211288,196608,0,196608,393216,682610]],[[0],[114602,311210,590655,414001,0,464487,445503,248895,52287],[652970,849578,1129023,952369,755761,1002855,983871,787263,590655,787263,1066708,890054,661095,940540,921556,724948,528340]],[[0],[15162,211770,501164,697772,501164,486484,383268,186660,0],[712934,909542,1198936,1395544,1208884,1184256,1081040,894380,697772,894380,1183774,1380382,1183774,1169094,1065878,869270,682610]],590655,697772⟩,⟨29,114688,(-16),(-16),[28,57],[],[[10631935,10173183,10631935,11090687,11025151,11090687,10631935,9404416,0],[0,4717767,4259015,3800263,3865799,3800263,4259015,4717767,4259015]],[[338329,10418539,10877291,11336043,11270507,11336043,10877291,10418539,0],[338328,5062252,4603500,4144748,4210284,4144748,4603500,5062252,0]],[[0],[10631935,10173183,10631935,11090687,11025151,11090687,10631935,9404416,0],[10631935,15349702,14890950,15349702,15808454,15742918,15808454,15349702,14890950,15349702,15808454,15742918,15808454,15349702,14890950,13663431,4259015]],[[0],[338329,10418539,10877291,11336043,11270507,11336043,10877291,10418539,0],[676657,10756867,15480791,15939543,16398295,16332759,16398295,15939543,15480791,15939543,16398295,16332759,16398295,15939543,15480791,10418539,0]],14890950,15480791⟩,⟨30,32768,(-2),0,[],[59,29],[],[],[[0]],[[0]],(-131072),0⟩,⟨31,122880,(-16),(-16),[30,61],[],[[9845503,8945664,9845503,10337023,10205951,10337023,9845503,8945664,0],[0,4259015,3767495,3275975,3407047,3275975,3767495,4259015,3767495]],[[338329,9599339,10090859,10582379,10451307,10582379,10090859,9191020,0],[338328,4603500,4111980,3620460,3751532,3620460,4111980,4603500,0]],[[0],[9845503,8945664,9845503,10337023,10205951,10337023,9845503,8945664,0],[9845503,14104518,13612998,14104518,14596038,14464966,14596038,14104518,13612998,14104518,14596038,14464966,14596038,14104518,13612998,12713159,3767495]],[[0],[338329,9599339,10090859,10582379,10451307,10582379,10090859,9191020,0],[676657,9937667,14202839,14694359,15185879,15054807,15185879,14694359,14202839,14694359,15185879,15054807,15185879,14694359,13794520,9191020,0]],13612998,14202839⟩,⟨32,65536,(-16),(-16),[31,63],[],[[262144,0,262144,126630,262688,544,151146,153663,269888],[0,116225,118742,269344,7200,143258,7744,269888,7744]],[[222310,206802,118400,19534,190452,0,97209,276717,202082],[74635,0,179508,276717,86265,257183,158317,69915,54407]],[[0],[262144,0,262144,126630,262688,544,151146,153663,269888],[262144,378369,380886,531488,380886,531488,395974,532032,269888,532032,423007,539232,296921,421034,423551,539776,277632]],[[0],[222310,206802,118400,19534,190452,0,97209,276717,202082],[296945,281437,401818,499027,483519,479493,463985,467169,276717,456225,553434,478799,533900,459265,360399,331124,256489]],269888,276717⟩,⟨33,81920,(-16),(-16),[32,65],[],[[7744,335424,663104,1646144,1966080,1638400,655360,327680,0],[1966080,1638400,655360,327680,0,319936,647616,1630656,1958336]],[[0,327680,655360,1638400,1966080,1638400,655360,327680,0],[1966080,1638400,655360,327680,0,327680,655360,1638400,1966080]],[[0],[7744,335424,663104,1646144,1966080,1638400,655360,327680,0],[1973824,2301504,2629184,3612224,3932160,3604480,3276800,2293760,1966080,2293760,3276800,3604480,3924416,3596736,2613696,2286016,1958336]],[[0],[0,327680,655360,1638400,1966080,1638400,655360,327680,0],[1966080,2293760,2621440,3604480,3932160,3604480,3276800,2293760,1966080,2293760,3276800,3604480,3932160,3604480,2621440,2293760,1966080]],1966080,1966080⟩,⟨34,65536,(-16),(-16),[33,67],[],[[36451,298595,530406,268262,368488,262144,524288,262144,0],[838788,576644,314500,576644,470300,570526,0,540193,802337]],[[90618,352762,530406,268262,356854,262144,524288,262144,0],[530406,268262,6118,268262,173552,262144,0,177644,439788]],[[0],[36451,298595,530406,268262,368488,262144,524288,262144,0],[875239,1137383,1369194,1107050,1207276,1107050,1363076,1100932,838788,1100932,1332743,1094814,1170825,1064481,1326625,1064481,802337]],[[0],[90618,352762,530406,268262,356854,262144,524288,262144,0],[621024,883168,1060812,798668,887260,798668,1054694,792550,530406,792550,970194,786432,796642,701932,964076,701932,439788]],838788,530406⟩,⟨35,98304,(-16),(-16),[34,69],[],[[44194,437410,201315,1255412,1091572,1243177,222928,393216,0],[1255412,862196,405451,12235,163840,0,393216,818002,1211218]],[[90617,483833,877049,1301835,1144151,1241423,786432,393216,0],[1301835,908619,453628,60412,157684,0,393216,818002,1211218]],[[0],[44194,437410,201315,1255412,1091572,1243177,222928,393216,0],[1299606,1692822,1456727,2510824,2346984,2498589,2105373,1648628,1255412,1648628,2073414,2466630,2302790,2454395,1434146,1604434,1211218]],[[0],[90617,483833,877049,1301835,1144151,1241423,786432,393216,0],[1392452,1785668,2178884,2603670,2445986,2543258,2150042,1695051,1301835,1695051,2119837,2513053,2355369,2452641,1997650,1604434,1211218]],1255412,1301835⟩,⟨37,147456,(-16),(-16),[36,73],[],[[8159232,7569408,8159232,8355840,8421376,8355840,8159232,7569408,0],[0,2882759,2292935,2096327,2030791,2096327,2292935,2882759,2292935]],[[338329,7814764,8404588,8601196,8666732,8321387,8404588,7814764,0],[338328,3227244,2637420,2720621,2375276,2440812,2637420,3227244,0]],[[0],[8159232,7569408,8159232,8355840,8421376,8355840,8159232,7569408,0],[8159232,11041991,10452167,11041991,11238599,11304135,11238599,11041991,10452167,11041991,11238599,11304135,11238599,11041991,10452167,9862343,2292935]],[[0],[338329,7814764,8404588,8601196,8666732,8321387,8404588,7814764,0],[676657,8153092,11042008,11631832,11828440,11893976,11548631,11631832,11042008,11631832,11828440,11893976,11548631,11631832,11042008,7814764,0]],10452167,11042008⟩,⟨38,73728,(-16),(-16),[37,75],[],[[99129,339106,608049,313137,351126,294912,589824,294912,0],[608049,313137,18225,313137,256923,294912,0,268943,508920]],[[330306,385529,650235,355323,588460,285157,589824,294912,0],[650235,355323,60411,355323,61775,294912,0,264706,319929]],[[0],[99129,339106,608049,313137,351126,294912,589824,294912,0],[707178,947155,1216098,921186,959175,921186,1197873,902961,608049,902961,1116969,884736,860046,858767,1098744,803832,508920]],[[0],[330306,385529,650235,355323,588460,285157,589824,294912,0],[980541,1035764,1300470,1005558,1238695,1005558,1240059,945147,650235,945147,970164,884736,908389,854530,909753,614841,319929]],608049,650235⟩,⟨39,98304,(-16),(-16),[38,77],[],[[35082,428298,821514,2001162,2359296,1966080,786432,393216,0],[2359296,1966080,786432,393216,0,358134,751350,1930998,2324214]],[[16432,409648,802864,1982512,2359296,1966080,786432,393216,0],[2359296,1966080,786432,393216,0,376784,770000,1949648,2342864]],[[0],[35082,428298,821514,2001162,2359296,1966080,786432,393216,0],[2394378,2787594,3180810,4360458,4718592,4325376,3932160,2752512,2359296,2752512,3932160,4325376,4683510,4290294,3110646,2717430,2324214]],[[0],[16432,409648,802864,1982512,2359296,1966080,786432,393216,0],[2375728,2768944,3162160,4341808,4718592,4325376,3932160,2752512,2359296,2752512,3932160,4325376,4702160,4308944,3129296,2736080,2342864]],2359296,2359296⟩,⟨40,65536,2,0,[],[79,39],[],[],[[0]],[[0]],(-262144),0⟩]
set_option maxRecDepth 200000 in
private def h3_f1_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[],[(14,0)],[(4,1),(15,0)],[(16,0)],[],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[],[(24,0)],[(1,2),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[],[(29,0)],[(12,1),(30,0)],[(6,2),(31,0)],[],[],[(0,3),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,3),(8,1)],[(16,1)],[],[],[],[(3,1),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,4),(2,4),(11,1),(20,1)],[(4,4)],[(1,3),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,5),(14,2)],[(1,4),(9,2),(25,1)],[(6,4)],[(0,5),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,2),(7,4),(28,1)],[],[],[],[(29,1)],[(8,2),(18,2)],[(12,3),(30,1)],[(4,6)],[(0,6),(6,5),(19,2),(31,1)],[],[],[(2,6),(20,2)]]
set_option maxRecDepth 200000 in
private def h3_f1_domL : List (List Nat) := [[22,30,31,32,38,39,40,41,42,48,49,50,58],[21,22,23,29,33,38,42,47,51,57,58,59],[21,22,23,29,33,38,42,47,51,57,58,59],[13,20,21,23,24,29,33,37,43,47,51,56,57,59,60,67],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,43,44,45,46,52,55,61,65,66,67,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[62],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,55,61,65,66,68,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[18],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[20,21,22,23,24,29,33,36,38,42,44,47,51,56,57,58,59,60,67,76],[71],[13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[3,4,5,10,11,15,16,19,25,27,35,36,44,45,53,55,61,64,65,69,70,75,76,77],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,43,44,45,46,52,55,61,65,66,67,68,69,75,76,77],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77],[72],[12,13,14,20,21,23,24,28,29,33,34,36,37,43,44,46,47,51,52,56,57,59,60,66,67,68,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[2,3,4,5,6,10,11,15,16,26,27,35,36,44,45,53,54,55,61,64,65,69,70,74,75,76,77,78],[80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,19,25,26,27,35,36,44,45,53,54,55,61,64,65,69,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[79],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,11,12,13,14,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,66,67,68,76],[2,3,4,5,6,10,15,16,26,27,35,36,44,45,53,54,64,69,70,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[3,4,11,12,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,75,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[3,4,11,12,13,14,15,19,25,27,28,34,35,36,43,44,45,46,52,55,61,65,66,67,68,69,75,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,19,25,26,27,35,36,44,45,53,54,55,61,64,65,69,70,74,75,76,77],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[3,4,11,12,14,15,19,25,27,28,34,35,36,43,44,45,46,52,55,61,65,66,67,68,69,75,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[9],[3,4,5,10,11,15,16,19,25,27,35,36,44,45,53,55,61,64,65,69,70,75,76,77]]
private def h3_f1_domMs : List Nat := [290209229724188672,1011203535898935296,1011203535898935296,149521909108689608704,2236182634561536000,76705133309969502369808,2236182634561536000,76705133309969502369808,76075602139657110843408,265451002726551560706104,75707673887732998873104,586772509315104730317948,75707673887732998873104,265598567680738075400248,265082063271091549800504,265082063271091549800504,75707673887732998873104,586772509315104730317948,75707673887732998873104,4611686018427387904,265082063271091549800504,265450993719352305965112,75707673887732998873104,262144,76705133309969502369808,265451002726551560706104,265082063271091549800504,586772509315104730317948,75707673878799466889216,2361183241434822606848,75707673887732998873088,586772509315104730317948,266281101635882670722104,265598567680738075400248,284541054411447436641404,4722366482869645213696,76076325108143929454592,265451002726551560706104,587402040485417087765628,1208925819614629174706176,290209229724188672,595027427288089754730750,290209229724188672,587402040485417121844348,586772509315104730317948,76075602139657110843408,290209229724188672,604462909807314587353088,2236182634561536000,586772509315104730317948,76077944011463377582096,587362805125463436002428,290209229724188672,595027427288089754730750,114482840193828001478680,595027427288089754730750,76705133309969502369808,517738413742787424272,290209229724188672,1,290209229724188672,517738413742787424272,586772509315104730317948,586772509315104730317948,114482840228909428570136,595027427288089754730750,290209229724188672,285170585581759828167804,76705133309969502369808,595027427288089754730750,290209229724188672,256,290209229724188672,517738413742787424272,586772509315104730317948,586772509315104730317948,114482840228909428561944,595027427288089754730750,290209229724188672,512,266281101635882670722104]
private def h3_f1_rows2 : List Int := [-1504,-864,-631,0,-431,311,-391,326,-825,1638,-4407,3336,-4188,1676,3134,3270,-5064,5578,-4179,23120,2998,1894,-2680,26320,1032,2437,3285,5867,-3320,35300,-3064,5307,3345,1585,4412,46976,-2296,2337,3817,46208,-1504,8908,-1504,4242,6583,-120,-1504,36900,-391,5569,134,4566,-1504,8652,1607,7052,901,-760,-1504,57472,-1504,-504,6469,5222,1672,9568,-1504,4108,776,10812,-1504,55168,-1504,264,7044,4947,1680,10616,-1504,40100,3296]
private def h3_f1_cols2 : List Int := [0,22535,16207,12934,11853,12937,16277,22727,0,0,13974,9140,6600,5843,6600,9140,14120,22748,0,9140,5152,3331,2800,3331,5152,9140,16270,12934,6600,3331,2152,1828,2152,3331,6600,12990,11946,5843,2800,1828,1504,1828,2800,5843,12088,12934,6600,3331,2152,1828,2152,3331,6600,13118,16308,9140,5152,3331,2800,3331,5152,9192,0,22716,14120,9140,6600,5843,6600,9192,14172,0,0,22716,16305,12966,11968,12979,16375,0,0]
set_option maxRecDepth 200000 in
private def h3_f1_bands2 : List BandAny := [.b0 20 8 (-2) 0 [19,39,59,79],.b0 24 8 (-4) 6 [23,47,71],.b0 30 8 (-2) 0 [29,59],.b0 36 12 0 0 [35,71],.b0 40 16 2 0 [39,79],.b1 6 2 (-54) (-58) [5,11,17,41,53,65,77] [59,71,35,29,47,23] [[115,512,384,512,465,512,384,512,0],[0,112,242,454,376,454,276,444,397],[183,166,183,103,0,166,183,166,183],[374,358,374,232,0,358,273,358,374],[392,392,321,384,0,384,161,392,384],[63,63,0,31,31,31,39,63,63],[40,40,16,8,0,8,16,40,40]] [[142,617,585,617,585,617,585,617,0],[0,250,330,697,811,1004,900,1064,1096],[43,43,43,35,0,10,35,35,35],[22,22,14,0,14,14,14,14,14],[121,121,113,0,105,74,73,113,113],[40,40,16,8,0,0,8,32,32],[48,48,24,8,0,8,16,40,40]] [[0],[115,512,384,512,465,512,384,512,0],[115,512,624,754,966,888,966,919,966,919,966,909,966,909,956,909,397],[298,695,807,937,1149,1132,1149,1132,1149,1132,1149,1132,1149,1132,1149,1132,1149,1132,1149,1132,1149,1122,1139,1092,580],[672,1069,1181,1311,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1507,1523,1497,1513,1466,954],[1064,1461,1573,1703,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1915,1907,1915,1907,1915,1907,1915,1907,1905,1897,1850,1338],[1127,1524,1636,1766,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1978,1970,1968,1960,1913,1401],[1167,1564,1676,1806,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2010,2008,2000,1953,1441]] [[0],[142,617,585,617,585,617,585,617,0],[142,617,867,947,1314,1428,1621,1589,1681,1713,1681,1713,1681,1713,1681,1713,1096],[185,660,910,990,1357,1471,1664,1664,1724,1756,1756,1756,1756,1756,1756,1756,1756,1756,1748,1748,1748,1748,1748,1748,1131],[207,682,932,1012,1379,1493,1686,1686,1746,1778,1778,1778,1778,1778,1778,1778,1778,1778,1778,1770,1770,1770,1770,1770,1770,1770,1762,1762,1762,1762,1762,1762,1145],[328,803,1053,1133,1500,1614,1807,1807,1867,1899,1899,1899,1899,1899,1899,1899,1899,1899,1899,1899,1891,1891,1891,1891,1891,1891,1891,1883,1883,1883,1883,1883,1883,1883,1875,1875,1875,1875,1875,1875,1258],[368,843,1093,1173,1540,1654,1847,1847,1907,1939,1939,1939,1939,1939,1939,1939,1939,1939,1939,1939,1939,1931,1931,1931,1931,1931,1931,1931,1923,1923,1923,1923,1923,1923,1923,1915,1915,1915,1915,1915,1915,1915,1907,1907,1907,1907,1907,1907,1290],[416,891,1141,1221,1588,1702,1895,1895,1955,1987,1987,1987,1987,1987,1987,1987,1987,1987,1987,1987,1987,1987,1979,1979,1979,1979,1979,1979,1979,1971,1971,1971,1971,1971,1971,1971,1963,1963,1963,1963,1963,1963,1963,1955,1955,1955,1955,1955,1955,1955,1947,1947,1947,1947,1947,1947,1330]] 2018 1971,.b1 7 6 (-88) (-88) [6,13,20,27,34,41,48,55,62,69,76] [] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0,.b1 8 4 (-42) (-34) [7,15,31,55,63] [71,79,39,47,23] [[115,497,369,497,450,497,369,497,0],[12,12,12,12,12,1,7,0,12],[33,33,3,33,1,33,0,33,33],[110,0,110,110,110,110,110,98,110],[16,16,0,16,0,16,0,16,16]] [[143,618,617,618,571,618,586,618,0],[0,0,0,0,0,0,0,1,0],[9,10,2,10,0,10,0,10,9],[480,479,480,479,480,0,480,398,480],[0,0,0,0,0,0,0,0,0]] [[0],[115,497,369,497,450,497,369,497,0],[127,509,509,509,509,509,509,509,509,509,509,509,498,509,497,509,12],[160,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,45],[270,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,155],[286,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,171]] [[0],[143,618,617,618,571,618,586,618,0],[143,618,618,618,618,618,618,618,619,618,619,618,619,618,619,618,0],[152,627,628,628,628,628,628,628,628,629,628,629,628,629,628,629,628,629,628,629,628,629,628,627,9],[632,1107,1108,1108,1108,1108,1108,1108,1108,1109,1108,1109,1108,1109,1108,1109,1108,1109,1108,1109,1108,1109,1108,1109,1108,1109,1108,1109,1108,1109,1108,1107,489],[632,1107,1108,1108,1108,1108,1108,1108,1108,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,1108,1107,489]] 668 1109,.b1 9 6 (-56) (-56) [8,17,26,44,53,62,80] [71,35] [[115,833,783,832,833,832,783,833,0],[50,0,62,50,49,50,62,49,62],[52,13,0,52,52,52,22,39,52],[39,0,39,20,39,20,39,0,39],[96,96,96,0,96,96,96,96,96],[64,64,64,62,64,64,0,52,64],[24,24,24,24,24,24,0,12,24]] [[142,953,938,952,953,952,938,953,0],[25,10,25,0,24,25,24,24,25],[70,54,0,64,70,70,70,68,70],[43,28,58,24,58,24,58,0,43],[8,8,0,4,8,4,0,8,8],[3,7,11,0,3,3,11,3,3],[24,13,17,20,24,24,0,17,24]] [[0],[115,833,783,832,833,832,783,833,0],[165,883,833,895,883,894,895,895,882,895,895,894,895,895,882,895,62],[217,935,896,947,935,946,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,934,947,114],[256,974,935,986,974,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,973,986,153],[352,1070,1070,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,1082,249],[416,1134,1134,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,313],[440,1158,1158,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,337]] [[0],[142,953,938,952,953,952,938,953,0],[167,978,963,978,978,977,978,978,977,978,977,977,978,977,977,978,25],[237,1048,1033,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1048,1047,1048,95],[280,1091,1076,1106,1091,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,1105,1106,1090,1091,138],[288,1099,1099,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1099,1099,146],[291,1102,1106,1117,1121,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1125,1117,1117,1102,1102,149],[315,1126,1130,1141,1145,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1149,1141,1141,1126,1126,173]] 1170 1149,.b1 11 10 (-56) (-56) [10,21,32,43,54,65,76] [] [[115,1897,1993,1993,1983,1993,1993,1897,0],[0,96,96,96,96,96,96,96,69],[0,37,37,37,7,37,37,37,10],[124,117,0,124,70,124,124,124,124],[115,208,208,168,65,168,208,208,0],[40,40,40,0,0,0,40,40,40],[115,184,184,120,120,120,184,184,0]] [[143,2018,2104,2104,2104,2104,2104,2018,0],[41,86,86,86,81,86,86,86,0],[52,86,86,86,86,86,86,86,0],[62,0,13,62,62,62,14,7,62],[142,225,225,185,185,185,225,225,0],[40,40,0,0,0,0,40,40,40],[142,280,280,216,240,240,280,280,0]] [[0],[115,1897,1993,1993,1983,1993,1993,1897,0],[115,1897,1993,2089,2089,2089,2089,2089,2089,2089,2089,2089,2089,2089,2062,1966,69],[115,1897,1993,2089,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2126,2099,2072,1976,79],[239,2021,2117,2213,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2250,2223,2196,2100,203],[354,2136,2232,2328,2421,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2458,2431,2404,2308,2100,203],[394,2176,2272,2368,2461,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2498,2471,2444,2348,2140,243],[509,2291,2387,2483,2576,2645,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2682,2655,2628,2532,2348,2140,243]] [[0],[143,2018,2104,2104,2104,2104,2104,2018,0],[184,2059,2145,2190,2190,2190,2190,2190,2190,2190,2190,2190,2190,2190,2104,2018,0],[236,2111,2197,2242,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2276,2190,2104,2018,0],[298,2173,2259,2304,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2338,2252,2166,2080,62],[440,2315,2401,2484,2529,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2477,2391,2305,2080,62],[480,2355,2441,2524,2569,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2517,2431,2345,2120,102],[622,2497,2635,2721,2804,2849,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2883,2797,2711,2625,2400,2120,102]] 2682 2883,.b1 12 4 (-12) (-18) [11] [59,71,35,47,23] [[576,400,256,144,64,16,0,16,64]] [[1280,1008,768,560,384,240,128,48,0]] [[0],[576,400,256,144,64,16,0,16,64]] [[0],[1280,1008,768,560,384,240,128,48,0]] 0 (-16),.b1 13 12 (-48) (-48) [12,25,38,51,64,77] [] [[115,1841,1906,1892,1892,1892,1906,1841,0],[1,14,14,0,14,0,14,14,14],[180,194,98,128,0,86,60,194,180],[194,175,93,194,194,194,0,194,194],[115,176,176,112,128,112,176,176,0],[48,48,0,0,0,0,0,48,48]] [[142,1961,2026,2011,2012,2012,2026,1961,0],[14,17,17,3,17,0,17,17,17],[117,131,0,117,82,117,28,131,117],[59,0,59,59,19,59,37,0,59],[152,296,296,232,248,232,296,296,0],[96,96,48,0,48,96,96,96,96]] [[0],[115,1841,1906,1892,1892,1892,1906,1841,0],[116,1842,1907,1920,1920,1906,1920,1920,1920,1920,1920,1906,1920,1920,1920,1855,14],[296,2022,2087,2101,2114,2114,2100,2114,2114,2114,2114,2114,2100,2114,2114,2114,2114,2114,2100,2114,2114,2114,2100,2035,194],[490,2216,2281,2295,2308,2308,2295,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2308,2294,2229,388],[605,2331,2396,2457,2471,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2470,2405,2229,388],[653,2379,2444,2505,2519,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2532,2518,2453,2277,436]] [[0],[142,1961,2026,2011,2012,2012,2026,1961,0],[156,1975,2040,2043,2043,2029,2043,2043,2043,2043,2043,2029,2043,2043,2043,1978,17],[273,2092,2157,2171,2174,2174,2160,2174,2174,2174,2174,2174,2160,2174,2174,2174,2174,2174,2160,2174,2174,2174,2160,2095,134],[332,2151,2216,2230,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2233,2219,2154,193],[484,2303,2447,2512,2526,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2529,2515,2450,2154,193],[580,2399,2543,2608,2622,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2625,2611,2546,2250,289]] 2532 2625,.b1 14 6 (-40) (-40) [13,27,41,55,69] [] [[115,196,172,108,124,108,120,144,0],[106,82,58,15,24,0,24,0,20],[106,82,62,38,28,4,24,0,24],[952,928,904,358,0,344,870,846,866],[130,106,82,58,34,10,0,24,44]] [[142,348,324,260,244,260,272,296,0],[148,92,68,32,0,12,36,11,4],[114,140,96,60,24,0,4,28,32],[862,826,782,262,0,726,750,754,718],[116,140,96,48,24,0,4,28,32]] [[0],[115,196,172,108,124,108,120,144,0],[221,302,278,254,230,220,226,250,226,216,192,168,144,168,144,164,20],[327,408,384,364,340,330,332,356,332,326,302,278,254,274,250,274,250,240,216,192,168,192,168,188,44],[1279,1360,1336,1316,1292,1282,1284,1308,1284,1278,1254,1230,1206,1226,1202,1226,1202,1192,1168,1144,1120,1144,1120,1140,1116,1106,1082,1062,1038,1058,1034,1054,910],[1409,1490,1466,1446,1422,1412,1414,1438,1414,1408,1384,1360,1336,1356,1332,1356,1332,1322,1298,1274,1250,1274,1250,1270,1246,1236,1212,1192,1168,1188,1164,1184,1160,1150,1126,1106,1082,1102,1078,1098,954]] [[0],[142,348,324,260,244,260,272,296,0],[290,496,472,416,392,408,420,444,388,364,328,296,308,332,307,300,4],[404,610,636,612,568,532,548,560,584,540,504,468,444,448,472,476,440,396,360,336,360,364,339,332,36],[1266,1472,1498,1474,1438,1394,1410,1422,1446,1410,1366,1330,1306,1310,1334,1338,1302,1266,1222,1198,1222,1226,1230,1194,1158,1114,1110,1114,1118,1093,1086,1050,754],[1382,1588,1614,1638,1614,1578,1534,1550,1562,1586,1550,1506,1470,1446,1450,1474,1478,1442,1406,1362,1338,1362,1366,1370,1334,1298,1254,1250,1254,1258,1262,1226,1190,1146,1142,1146,1150,1125,1118,1082,786]] 1250 1338,.b1 17 16 (-32) (-32) [16,33,50,67] [] [[114,2065,2257,2257,2257,2257,2257,2065,0],[0,40,40,40,40,40,40,40,0],[115,553,553,553,514,553,553,553,0],[64,64,0,64,0,64,64,64,64]] [[143,2185,2377,2377,2377,2377,2377,2185,0],[189,189,189,189,189,192,192,192,0],[142,673,529,673,634,673,529,673,0],[0,0,0,0,0,0,0,0,0]] [[0],[114,2065,2257,2257,2257,2257,2257,2065,0],[114,2065,2257,2297,2297,2297,2297,2297,2297,2297,2297,2297,2297,2297,2257,2065,0],[229,2180,2618,2810,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2850,2810,2618,2065,0],[293,2244,2682,2874,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2914,2874,2682,2129,64]] [[0],[143,2185,2377,2377,2377,2377,2377,2185,0],[332,2374,2566,2566,2566,2566,2566,2569,2569,2569,2569,2569,2569,2569,2377,2185,0],[474,2516,3047,3239,3239,3239,3239,3239,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3050,2858,2185,0],[474,2516,3047,3239,3239,3239,3239,3239,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3242,3050,2858,2185,0]] 2914 3242,.b1 19 18 (-32) (-32) [18,37,56,75] [] [[115,1841,1920,1905,1883,1905,1920,1841,0],[83,61,46,0,61,61,73,69,73],[115,329,273,329,259,329,273,329,0],[87,83,11,72,87,72,0,15,87]] [[142,1961,2003,1988,2003,1988,2003,1961,0],[0,42,57,42,57,42,57,53,57],[143,450,394,450,379,450,394,450,0],[85,104,108,104,108,104,0,104,94]] [[0],[115,1841,1920,1905,1883,1905,1920,1841,0],[198,1924,2003,1988,1966,1988,2003,1981,1993,1989,1993,1981,1993,1989,1993,1914,73],[313,2039,2253,2332,2317,2332,2317,2332,2317,2332,2318,2332,2318,2332,2318,2322,2318,2322,2318,2322,2318,2322,2243,1914,73],[400,2126,2340,2419,2415,2419,2415,2419,2415,2419,2415,2419,2415,2419,2415,2419,2405,2419,2405,2419,2405,2419,2405,2409,2405,2409,2405,2409,2405,2409,2330,2001,160]] [[0],[142,1961,2003,1988,2003,1988,2003,1961,0],[142,1961,2003,2045,2060,2045,2060,2045,2060,2056,2060,2056,2060,2056,2060,2018,57],[285,2104,2411,2453,2495,2510,2495,2510,2495,2510,2506,2510,2506,2510,2506,2510,2506,2510,2506,2510,2506,2510,2468,2018,57],[370,2189,2496,2538,2580,2599,2614,2618,2614,2618,2614,2618,2614,2618,2614,2618,2614,2618,2614,2618,2614,2618,2614,2618,2614,2618,2614,2610,2614,2604,2562,2112,151]] 2405 2614,.b2 18 6 0 0 269 17 53 [71,35] [(2,235),(3,193),(4,169),(5,193),(6,174),(10,317),(16,167),(26,167),(27,239),(35,191),(36,215),(44,81),(45,176),(53,0),(54,122),(64,122),(70,64),(74,125),(75,149),(76,42),(77,136),(78,64)] [(1,229),(2,157),(3,133),(4,144),(5,120),(6,144),(7,168),(17,171),(26,117),(27,174),(35,61),(36,102),(44,54),(45,78),(53,30),(54,102),(63,126),(73,119),(74,95),(75,76),(76,100),(77,58),(78,0)],.b2 28 12 0 0 281 27 55 [] [(2,233),(3,185),(4,158),(5,186),(6,195),(10,218),(16,153),(26,281),(27,146),(35,233),(36,0),(44,2),(45,160),(53,120),(54,134),(64,154),(70,183),(74,221),(75,229),(76,130),(77,231),(78,183)] [(1,146),(2,98),(3,40),(4,98),(5,52),(6,60),(7,108),(17,175),(26,147),(27,33),(35,121),(36,96),(44,97),(45,48),(53,7),(54,0),(63,48),(73,52),(74,86),(75,95),(76,70),(77,96),(78,48)],.b2 29 28 0 0 3889 28 57 [] [(20,2552),(21,2729),(22,2712),(23,2729),(24,2552),(29,2729),(33,2729),(36,142),(38,2712),(42,2712),(44,0),(47,2729),(51,2729),(56,2552),(57,2729),(58,2712),(59,2729),(60,2552),(67,2409),(76,120)] [(4,235),(12,1240),(13,1289),(14,1240),(20,1272),(24,1272),(28,1240),(34,1240),(36,142),(37,1289),(43,1289),(44,0),(46,1240),(52,1240),(56,1272),(60,1272),(66,1240),(67,1289),(68,1240)],.b2 31 30 0 0 3577 30 61 [] [(13,2297),(20,2424),(21,2553),(22,2520),(23,2553),(24,2424),(29,2553),(33,2553),(36,142),(37,2297),(38,2520),(42,2520),(43,2297),(44,0),(47,2553),(51,2553),(56,2424),(57,2553),(58,2520),(59,2553),(60,2424),(67,2297),(76,120)] [(4,235),(12,1144),(13,1177),(14,1144),(20,1144),(24,1144),(28,1144),(34,1144),(36,142),(37,1177),(43,1177),(44,0),(46,1144),(52,1144),(56,1144),(60,1144),(66,1144),(67,1177),(68,1144)],.b2 32 16 0 0 167 31 63 [] [(2,130),(3,66),(4,130),(5,75),(6,63),(10,122),(16,55),(26,167),(27,44),(35,109),(36,3),(44,45),(45,44),(53,98),(54,0),(64,90),(70,31),(74,97),(75,78),(76,22),(77,86),(78,22)] [(2,144),(3,80),(4,144),(5,89),(6,70),(10,135),(16,76),(26,166),(27,68),(35,122),(36,121),(44,163),(45,57),(53,122),(54,0),(64,111),(70,45),(74,103),(75,91),(76,36),(77,100),(78,36)],.b2 33 20 0 0 396 32 65 [] [(3,296),(4,396),(5,292),(10,199),(11,132),(15,132),(16,52),(19,132),(25,132),(27,292),(35,289),(36,330),(44,241),(45,292),(53,161),(55,132),(61,80),(64,52),(65,132),(69,80),(70,0),(75,253),(76,271),(77,240)] [(1,476),(2,236),(3,156),(4,125),(5,143),(6,223),(7,424),(17,424),(26,184),(27,235),(35,104),(36,155),(44,66),(45,107),(53,104),(54,187),(63,424),(73,424),(74,184),(75,80),(76,0),(77,80),(78,180)],.b2 34 16 0 0 569 33 67 [] [(3,49),(4,261),(5,42),(11,330),(12,266),(14,263),(15,327),(19,330),(25,327),(27,9),(28,266),(34,263),(35,141),(36,129),(43,152),(44,175),(45,9),(46,266),(52,263),(55,330),(61,275),(65,330),(66,266),(67,156),(68,263),(69,275),(75,17),(76,146),(77,0)] [(2,181),(3,370),(4,423),(5,367),(6,111),(10,358),(11,52),(15,52),(16,212),(19,116),(25,116),(26,182),(27,370),(35,314),(36,394),(44,252),(45,370),(53,186),(54,80),(55,52),(61,0),(64,212),(65,52),(69,0),(70,160),(74,83),(75,338),(76,308),(77,325)],.b2 35 24 0 0 311 34 69 [] [(2,101),(3,266),(4,311),(5,263),(6,31),(10,262),(16,116),(26,38),(27,266),(35,210),(36,218),(44,76),(45,266),(53,82),(54,0),(64,116),(70,64),(74,3),(75,234),(76,196),(77,221)] [(1,343),(2,186),(3,90),(4,115),(5,77),(6,173),(7,291),(17,291),(26,141),(27,229),(35,45),(36,197),(44,93),(45,101),(53,45),(54,197),(63,291),(73,291),(74,144),(75,48),(76,0),(77,45),(78,141)],.b2 37 36 0 0 2802 36 73 [] [(12,1816),(13,1961),(14,1816),(20,2040),(21,2025),(23,2025),(24,2040),(28,1816),(29,2025),(33,2025),(34,1816),(36,142),(37,1961),(43,1961),(44,0),(46,1816),(47,2025),(51,2025),(52,1816),(56,2040),(57,2025),(59,2025),(60,2040),(66,1816),(67,1961),(68,1816),(76,120)] [(4,235),(12,856),(13,841),(14,856),(20,760),(24,760),(28,856),(34,856),(36,142),(37,841),(43,841),(44,0),(46,856),(52,856),(56,760),(60,760),(66,856),(67,841),(68,856)],.b2 38 18 0 0 443 37 75 [] [(3,177),(4,326),(5,173),(11,314),(12,121),(14,121),(15,333),(19,343),(25,333),(27,301),(28,181),(34,171),(35,189),(36,313),(44,114),(45,241),(46,121),(52,110),(53,0),(55,317),(61,254),(65,306),(66,113),(68,113),(69,254),(75,155),(76,222),(77,142)] [(2,171),(3,221),(4,221),(5,217),(6,209),(10,261),(16,114),(26,198),(27,254),(35,202),(36,152),(44,0),(45,254),(53,61),(54,180),(64,182),(70,130),(74,73),(75,189),(76,106),(77,175),(78,111)],.b2 39 24 0 0 441 38 77 [] [(2,196),(3,292),(4,388),(5,292),(6,98),(10,245),(11,109),(15,81),(16,98),(26,98),(27,345),(35,289),(36,441),(44,298),(45,386),(53,202),(54,98),(55,112),(61,60),(64,98),(65,109),(69,29),(70,46),(74,98),(75,260),(76,273),(77,247),(78,0)] [(1,491),(2,290),(3,194),(4,168),(5,181),(6,277),(7,439),(17,439),(26,151),(27,239),(35,55),(36,143),(44,0),(45,152),(53,96),(54,248),(63,439),(73,439),(74,245),(75,149),(76,53),(77,149),(78,245)],.b3 10 4 4 8 2787 9 49 69 [59,79,29,39,19] [(3,184),(4,397),(5,181),(11,506),(12,442),(14,442),(15,506),(19,506),(25,506),(27,184),(28,442),(34,442),(35,128),(36,304),(44,162),(45,184),(46,442),(52,442),(53,0),(55,506),(61,454),(65,506),(66,442),(68,442),(69,466),(75,152),(76,282),(77,139)] [(2,171),(3,202),(4,174),(5,198),(6,171),(10,132),(16,132),(26,171),(27,184),(35,163),(36,81),(44,0),(45,184),(53,149),(54,132),(64,132),(70,132),(74,156),(75,220),(76,120),(77,156),(78,134)] [(1,2140),(2,1450),(3,535),(4,170),(5,593),(6,1485),(7,2112),(17,2112),(26,1544),(27,400),(35,612),(36,0),(44,46),(45,576),(53,532),(54,1448),(63,2142),(73,2098),(74,1480),(75,631),(76,256),(77,669),(78,1505)] [[-1,-1,-1,-1,-1,355,568,599,383,595,568,352,-1,-1,-1,-1,-1],[-1,-1,-1,-1,677,708,680,704,677,708,680,704,677,-1,-1,-1,-1],[-1,-1,-1,677,708,680,704,677,-1,677,708,680,704,677,-1,-1,-1],[-1,-1,638,613,644,616,640,613,638,613,677,616,640,613,677,-1,-1],[-1,316,690,626,478,626,690,316,574,677,669,605,397,605,669,677,-1],[-1,690,587,613,644,616,640,690,355,669,644,616,640,613,506,669,299],[-1,626,690,677,708,680,704,677,574,625,656,628,652,625,655,605,333],[488,690,638,574,677,708,680,704,677,668,640,664,637,-1,586,655,325],[368,638,-1,638,574,340,574,638,517,677,574,315,574,638,-1,625,277],[488,690,638,-1,662,726,662,662,662,726,677,662,640,613,638,617,311],[436,626,690,662,726,626,662,640,574,662,726,626,662,640,629,591,-1],[316,690,587,598,662,562,598,638,132,655,662,562,598,576,466,603,-1],[-1,638,690,626,424,626,650,586,574,132,655,591,282,591,615,132,-1],[-1,-1,638,598,662,574,598,576,638,598,662,562,598,576,586,-1,-1],[-1,-1,-1,662,726,626,662,640,-1,638,674,574,610,598,-1,-1,-1],[-1,-1,-1,-1,662,726,662,662,662,686,598,622,600,-1,-1,-1,-1],[-1,-1,-1,-1,-1,308,438,502,359,438,416,273,-1,-1,-1,-1,-1]],.b3 15 8 (-2) 0 969 14 44 74 [59,29] [(3,184),(4,309),(5,181),(11,154),(15,154),(19,154),(25,154),(27,191),(35,128),(36,216),(44,74),(45,184),(53,0),(55,154),(61,102),(65,154),(69,102),(75,152),(76,194),(77,139)] [(2,554),(3,345),(4,220),(5,342),(6,484),(10,512),(16,393),(26,506),(27,352),(35,289),(36,142),(44,0),(45,345),(53,161),(54,468),(64,366),(70,341),(74,456),(75,313),(76,120),(77,300),(78,386)] [(2,419),(3,152),(4,93),(5,153),(6,399),(10,312),(16,227),(26,423),(27,173),(35,219),(36,0),(44,4),(45,149),(53,91),(54,351),(64,227),(70,175),(74,373),(75,243),(76,124),(77,229),(78,301)] [[-1,-1,-1,-1,-1,738,863,735,526,668,793,665,-1,-1,-1,-1,-1],[-1,-1,-1,-1,708,821,693,496,708,499,577,702,638,-1,-1,-1,-1],[-1,-1,-1,708,499,374,496,666,-1,708,499,690,815,687,-1,-1,-1],[-1,-1,745,536,661,533,675,-1,666,-1,682,473,598,470,660,-1,-1],[-1,703,770,561,451,558,700,584,-1,660,628,419,309,416,558,660,-1],[-1,728,738,529,654,526,668,609,697,586,554,345,470,342,484,467,634],[-1,696,499,708,777,649,499,638,722,656,447,322,444,586,315,393,580],[568,499,666,-1,708,675,622,499,690,447,525,650,586,-1,495,315,506],[536,622,-1,666,-1,706,765,693,494,660,695,623,-1,495,-1,608,289],[659,506,520,-1,664,706,651,454,610,467,660,587,540,-1,608,391,235],[684,557,506,610,467,274,454,540,542,610,467,658,700,645,391,469,-1],[652,582,647,504,546,491,577,557,468,440,584,441,483,428,514,415,-1],[-1,622,672,529,336,516,602,570,-1,366,530,387,194,374,460,341,-1],[-1,-1,640,497,539,484,570,-1,495,-1,456,313,355,300,443,-1,-1],[-1,-1,-1,620,662,607,454,540,-1,558,415,222,402,488,-1,-1,-1],[-1,-1,-1,-1,610,560,505,454,558,415,493,535,488,-1,-1,-1,-1],[-1,-1,-1,-1,-1,608,650,595,452,538,580,525,-1,-1,-1,-1,-1]],.b3 16 8 2 (-2) 570 15 31 63 [79,47] [(3,174),(4,290),(5,170),(11,111),(15,111),(19,111),(25,110),(27,173),(35,117),(36,197),(44,55),(45,184),(53,0),(55,116),(61,63),(65,122),(69,70),(75,142),(76,175),(77,128)] [(2,161),(3,215),(4,149),(5,203),(6,161),(10,212),(16,132),(26,85),(27,238),(35,117),(36,206),(44,22),(45,238),(53,0),(54,217),(64,97),(70,104),(74,97),(75,172),(76,142),(77,150),(78,104)] [(2,253),(3,313),(4,238),(5,301),(6,257),(10,310),(16,222),(26,183),(27,325),(35,215),(36,184),(44,0),(45,336),(53,87),(54,312),(64,187),(70,202),(74,195),(75,270),(76,232),(77,248),(78,193)] [[-1,-1,-1,-1,-1,335,451,505,385,493,451,331,-1,-1,-1,-1,-1],[-1,-1,-1,-1,386,502,382,314,272,326,306,422,302,-1,-1,-1,-1],[-1,-1,-1,323,326,260,314,323,-1,271,325,259,375,271,-1,-1,-1],[-1,-1,334,412,528,408,334,-1,322,-1,278,332,407,320,278,-1,-1],[-1,385,358,412,496,400,358,305,-1,329,228,270,312,258,228,249,-1],[-1,409,345,412,528,408,345,348,258,267,161,215,290,203,161,227,202],[-1,396,349,391,507,387,349,316,355,224,278,212,266,224,111,132,140],[435,349,328,-1,283,387,328,348,323,285,278,394,274,-1,195,110,172],[422,328,-1,334,-1,303,387,462,432,440,394,289,-1,215,-1,148,117],[435,354,208,-1,354,387,340,301,334,283,274,307,260,-1,214,180,55],[414,322,360,208,283,253,308,277,272,214,282,252,260,214,187,221,-1],[401,354,328,380,413,366,277,301,217,152,214,289,292,267,221,159,-1],[-1,333,360,369,381,347,308,288,-1,97,152,227,197,205,159,104,-1],[-1,-1,339,380,413,366,288,-1,220,-1,97,172,175,150,167,-1,-1],[-1,-1,-1,359,392,345,266,220,-1,226,235,205,213,174,-1,-1,-1],[-1,-1,-1,-1,239,294,264,272,226,242,246,279,232,-1,-1,-1,-1],[-1,-1,-1,-1,-1,239,272,347,300,325,279,232,-1,-1,-1,-1,-1]],.b3 21 12 0 0 1681 20 41 62 [] [(3,184),(4,317),(5,181),(11,186),(15,186),(19,186),(25,186),(27,184),(35,128),(36,224),(44,82),(45,184),(53,0),(55,186),(61,134),(65,186),(69,134),(75,152),(76,202),(77,147)] [(1,1215),(2,936),(3,263),(4,33),(5,305),(6,957),(7,1143),(17,1159),(26,980),(27,397),(35,431),(36,295),(44,243),(45,305),(53,211),(54,992),(63,1183),(73,1117),(74,920),(75,313),(76,0),(77,345),(78,941)] [(2,530),(3,322),(4,235),(5,315),(6,460),(10,439),(16,296),(26,474),(27,320),(35,264),(36,142),(44,0),(45,318),(53,134),(54,500),(64,304),(70,256),(74,432),(75,290),(76,120),(77,273),(78,362)] [[-1,-1,-1,-1,1399,1532,1396,1117,489,1141,1327,1460,1324,-1,-1,-1,-1],[-1,-1,-1,1401,1122,449,219,1401,1143,1329,219,1343,1476,1340,-1,-1,-1],[-1,-1,1401,1122,449,219,491,1143,1401,1122,1345,1164,1297,1161,1345,-1,-1],[-1,1399,1120,581,714,578,1141,1327,-1,1345,1166,615,748,612,1166,1345,-1],[-1,1439,1160,487,612,529,1181,1367,1343,1297,1018,427,560,424,1039,1225,1287],[-1,1399,1120,489,622,489,1141,1327,1383,1215,936,395,528,392,957,1143,1241],[-1,481,1401,1176,1309,1173,491,1143,1349,1070,397,167,439,1091,1277,429,1159],[621,491,1178,1401,1500,1364,1178,1349,1164,1345,167,439,1091,1277,-1,1293,980],[581,1178,1369,-1,1367,1434,1369,1178,615,1166,1345,1345,1290,-1,1293,1114,431],[1176,1369,-1,1303,1106,499,186,1369,1127,617,1166,1311,1361,1306,1114,565,293],[1367,481,1303,1106,499,186,531,1127,1311,1106,617,1132,1182,1127,565,377,-1],[1407,1301,1104,549,599,544,1125,439,1265,1245,1048,583,633,578,1069,345,-1],[1367,1341,1144,537,497,569,1165,1126,1183,1199,1002,395,445,427,1023,-1,-1],[-1,1369,1178,497,507,529,1126,1317,-1,1117,920,363,413,358,941,-1,-1],[-1,-1,1369,1144,1194,1139,1317,1127,1251,1054,447,134,479,1075,-1,-1,-1],[-1,-1,-1,1335,1385,1330,186,1251,1127,447,134,479,1075,-1,-1,-1,-1],[-1,-1,-1,-1,1269,1319,1264,1067,497,1093,1143,1088,-1,-1,-1,-1,-1]],.b3 22 10 0 0 1777 21 43 65 [] [(3,114),(4,316),(5,111),(11,276),(12,164),(14,164),(15,276),(19,276),(25,276),(27,63),(28,164),(34,164),(35,49),(36,167),(44,66),(45,63),(46,164),(52,164),(55,276),(61,224),(65,276),(66,164),(68,164),(69,224),(75,13),(76,132),(77,0)] [(2,295),(3,387),(4,423),(5,383),(6,223),(10,459),(11,60),(15,59),(16,306),(19,190),(25,183),(26,306),(27,387),(35,331),(36,385),(44,243),(45,387),(53,203),(54,145),(55,66),(61,7),(64,306),(65,53),(69,0),(70,254),(74,197),(75,355),(76,308),(77,341),(78,125)] [(1,1338),(2,1151),(3,420),(4,176),(5,438),(6,1062),(7,1206),(17,1186),(26,1146),(27,341),(35,424),(36,45),(44,0),(45,469),(53,296),(54,1059),(63,1210),(73,1210),(74,1105),(75,464),(76,186),(77,459),(78,1006)] [[-1,-1,-1,-1,-1,409,611,703,498,699,539,334,-1,-1,-1,-1,-1],[-1,-1,-1,-1,573,775,699,659,571,663,699,659,499,-1,-1,-1,-1],[-1,-1,-1,735,663,699,659,735,336,582,663,699,659,582,-1,-1,-1],[-1,-1,735,501,703,587,547,466,735,459,582,587,647,470,582,-1,-1],[-1,522,663,554,701,551,663,369,623,582,607,495,559,495,607,582,-1],[-1,663,661,549,703,587,661,663,369,607,551,587,547,407,519,607,355],[-1,661,663,571,663,699,663,661,623,519,611,647,607,447,479,519,372],[554,663,735,342,571,663,699,663,683,611,647,607,447,283,530,479,397],[450,551,466,735,623,311,623,683,624,657,470,236,470,530,407,530,252],[554,663,582,466,473,631,584,617,582,631,584,617,401,470,530,555,269],[312,661,663,551,631,584,617,609,470,519,631,584,617,495,555,467,-1],[208,663,661,549,519,549,609,611,230,479,519,472,505,407,467,427,-1],[-1,421,663,551,517,551,611,369,470,217,479,421,375,407,427,-1,-1],[-1,-1,582,418,519,472,505,290,530,361,519,472,505,289,478,-1,-1],[-1,-1,-1,582,631,584,617,530,277,530,579,532,565,478,-1,-1,-1],[-1,-1,-1,-1,473,631,584,617,519,579,532,565,349,-1,-1,-1,-1],[-1,-1,-1,-1,-1,210,329,487,355,473,257,125,-1,-1,-1,-1,-1]],.b3 23 22 0 0 3896 22 45 68 [] [(4,235),(13,2129),(20,2232),(21,2289),(22,2232),(23,2289),(24,2232),(29,2289),(33,2289),(36,142),(37,2129),(38,2232),(42,2232),(43,2129),(44,0),(47,2289),(51,2289),(56,2232),(57,2289),(58,2232),(59,2289),(60,2232),(67,2129),(76,120)] [(4,235),(12,1000),(13,1009),(14,1000),(20,952),(24,952),(28,1000),(34,1000),(36,142),(37,1009),(43,1009),(44,0),(46,1000),(52,1000),(56,952),(60,952),(66,1000),(67,1009),(68,1000),(76,120)] [(4,235),(11,536),(12,664),(13,617),(14,664),(15,536),(19,536),(20,504),(24,504),(25,536),(28,664),(34,664),(36,142),(37,617),(43,617),(44,0),(46,664),(52,664),(55,536),(56,504),(60,504),(61,484),(65,536),(66,664),(67,617),(68,664),(69,484),(76,120)] [[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1235,2364,1235,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,2467,3129,2467,3129,2467,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,3232,3289,3298,3289,3298,3289,3232,-1,-1,-1,-1,-1],[-1,-1,-1,-1,377,3289,3298,3289,3184,3289,3298,3289,235,-1,-1,-1,-1],[-1,-1,-1,3232,3289,3232,3289,3232,3241,3232,3289,3232,3289,3232,-1,-1,-1],[-1,-1,2374,3289,3298,3289,3298,3289,3184,3289,3298,3289,3298,3289,2232,-1,-1],[-1,1142,3129,3298,3289,3232,3289,3298,3289,3298,3289,3232,3289,3298,3129,1000,-1],[-1,2271,2374,3289,3184,3241,3184,3289,3184,3289,3184,3241,3184,3289,2232,2129,-1],[-1,1142,3129,3298,3289,3232,3289,3298,3289,3298,3289,3232,3289,3298,3129,1000,-1],[-1,-1,2374,3289,3298,3289,3298,3289,3184,3289,3298,3289,3298,3289,2232,-1,-1],[-1,-1,-1,3232,3289,3232,3289,3232,3241,3232,3289,3232,3289,3232,-1,-1,-1],[-1,-1,-1,-1,262,3289,3298,3289,3184,3289,3298,3289,120,-1,-1,-1,-1],[-1,-1,-1,-1,-1,3232,3289,3298,3289,3298,3289,3232,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,2352,3129,2352,3129,2352,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1120,2249,1120,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]],.b3 25 20 0 0 838 24 49 74 [] [(4,235),(11,488),(12,568),(13,505),(14,568),(15,488),(19,488),(20,376),(24,376),(25,488),(28,570),(34,568),(36,142),(37,505),(43,505),(44,0),(46,568),(52,568),(55,488),(56,376),(60,376),(61,436),(65,488),(66,568),(67,505),(68,568),(69,436),(76,120)] [(2,214),(3,132),(4,132),(5,132),(6,143),(10,269),(16,123),(26,150),(27,149),(35,114),(36,132),(44,71),(45,149),(53,0),(54,151),(64,123),(70,71),(74,130),(75,81),(76,71),(77,132),(78,82)] [(2,251),(3,202),(4,146),(5,198),(6,200),(10,199),(16,137),(26,183),(27,182),(35,80),(36,146),(44,0),(45,206),(53,80),(54,218),(64,137),(70,137),(74,198),(75,80),(76,0),(77,80),(78,200)] [[-1,-1,-1,-1,-1,-1,449,367,-1,367,378,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,702,782,719,782,702,711,700,711,631,-1,-1,-1,-1],[-1,-1,-1,757,837,774,837,757,590,702,691,628,691,631,-1,-1,-1],[-1,-1,757,784,702,702,702,713,757,782,700,718,700,718,638,-1,-1],[-1,-1,839,719,654,717,637,648,837,719,637,682,637,682,691,638,-1],[-1,637,774,782,700,700,700,711,774,782,700,700,700,711,628,718,-1],[-1,719,837,717,654,717,637,717,837,684,568,568,568,579,691,682,150],[291,702,757,719,702,782,719,782,705,718,700,711,579,499,559,718,114],[-1,719,527,757,837,774,837,717,306,682,691,628,691,559,526,682,-1],[291,721,611,499,618,698,649,719,700,650,700,718,655,718,586,639,0],[293,717,693,717,654,717,620,717,691,618,602,682,620,682,639,568,-1],[-1,719,628,700,651,700,702,719,628,698,649,639,700,650,576,436,-1],[-1,639,691,717,654,717,637,587,691,635,586,576,637,587,639,-1,-1],[-1,-1,639,719,656,719,700,650,559,698,649,639,700,650,507,-1,-1],[-1,-1,-1,618,691,628,691,570,506,566,639,576,639,518,-1,-1,-1],[-1,-1,-1,-1,618,698,649,698,700,650,700,650,518,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,250,201,-1,252,202,-1,-1,-1,-1,-1,-1]],.b3 26 12 0 0 2435 25 51 77 [] [(3,197),(4,348),(5,197),(11,300),(12,106),(14,109),(15,300),(19,300),(25,300),(27,187),(28,106),(34,106),(35,128),(36,245),(44,100),(45,187),(46,106),(52,106),(53,0),(55,300),(61,248),(65,300),(66,106),(68,109),(69,248),(75,152),(76,220),(77,142)] [(2,507),(3,540),(4,584),(5,536),(6,447),(10,653),(15,70),(16,507),(26,532),(27,540),(35,484),(36,452),(44,310),(45,540),(53,356),(54,588),(64,488),(69,0),(70,436),(74,397),(75,508),(76,470),(77,495),(78,349)] [(1,1826),(2,1288),(3,437),(4,76),(5,351),(6,1191),(7,1695),(17,1674),(26,1372),(27,336),(35,472),(36,0),(44,8),(45,423),(53,303),(54,1229),(63,1698),(73,1698),(74,1235),(75,450),(76,76),(77,341),(78,1125)] [[-1,-1,-1,-1,-1,704,855,888,737,884,795,644,-1,-1,-1,-1,-1],[-1,-1,-1,-1,850,1001,884,836,807,840,884,855,747,-1,-1,-1,-1],[-1,-1,-1,953,840,884,836,953,370,807,840,884,880,807,-1,-1,-1],[-1,-1,953,737,888,737,642,553,953,613,832,690,832,681,832,-1,-1],[-1,840,840,785,829,781,840,694,759,832,784,640,684,636,784,832,-1],[-1,898,752,737,888,737,752,840,719,784,646,690,704,553,610,784,660],[-1,840,840,807,936,884,840,752,777,755,788,832,784,695,656,610,632],[785,840,953,694,807,840,888,840,901,788,832,784,695,318,755,656,584],[727,888,-1,953,759,659,762,901,818,843,697,589,616,755,-1,780,484],[785,840,788,-1,805,873,795,795,788,808,832,795,649,641,780,732,456],[833,752,840,697,808,770,795,700,688,697,808,770,795,674,732,564,-1],[775,840,752,695,760,682,700,788,588,656,614,636,704,626,558,604,-1],[-1,888,840,753,715,740,788,836,594,488,656,608,570,595,604,436,-1],[-1,-1,888,695,760,697,836,455,736,503,614,576,601,498,684,-1,-1],[-1,-1,-1,788,808,770,795,736,300,736,756,718,743,684,-1,-1,-1],[-1,-1,-1,-1,697,808,770,795,649,756,718,743,597,-1,-1,-1,-1],[-1,-1,-1,-1,-1,549,617,728,650,715,569,491,-1,-1,-1,-1,-1]],.b3 27 18 0 0 1547 26 53 80 [] [(3,190),(4,293),(5,181),(11,198),(15,128),(19,157),(25,143),(27,184),(35,128),(36,200),(44,58),(45,184),(53,0),(55,135),(61,69),(65,173),(69,51),(75,158),(76,178),(77,139)] [(1,1268),(2,1024),(3,435),(4,63),(5,369),(6,1007),(7,1145),(17,1122),(26,1065),(27,373),(35,437),(36,389),(44,303),(45,373),(53,245),(54,1194),(63,1191),(73,1205),(74,995),(75,467),(76,0),(77,397),(78,1061)] [(3,251),(4,355),(5,243),(10,190),(11,160),(15,177),(16,40),(19,164),(25,160),(27,247),(35,191),(36,263),(44,121),(45,247),(53,63),(55,188),(61,132),(64,56),(65,172),(69,137),(70,0),(75,219),(76,241),(77,202)] [[-1,-1,-1,-1,1458,1561,1449,1205,616,1197,1335,1438,1326,-1,-1,-1,-1],[-1,-1,-1,1466,1222,633,261,1396,1205,1343,191,1312,1415,1303,-1,-1,-1],[-1,-1,1425,1181,592,220,526,1164,1411,1167,1320,1255,1358,1246,1288,-1,-1],[-1,1452,1208,619,666,554,1191,1329,-1,1396,1263,627,730,618,1193,1273,-1],[-1,1468,1224,635,682,570,1207,1345,1306,1326,1082,493,596,484,1065,1208,1250],[-1,1452,1208,619,666,554,1191,1329,1322,1268,1024,435,538,426,1007,1145,1193],[-1,546,1403,1384,1487,1375,504,1142,1337,1093,504,132,438,1076,1214,446,1123],[573,530,1392,1441,1484,1372,1322,1319,1249,1318,114,420,1058,1196,-1,1191,1065],[557,1351,1389,-1,1426,1498,1407,1337,648,1251,1354,1323,1284,-1,1173,1134,437],[1378,1348,-1,1403,1193,665,198,1334,1322,595,1238,1280,1300,1261,1116,506,303],[1394,524,1362,1152,624,157,554,1218,1348,1138,610,1223,1243,1204,488,372,-1],[1391,1389,1179,651,551,581,1245,442,1249,1333,1123,595,615,576,1189,314,-1],[1375,1405,1195,667,567,597,1261,1263,1191,1263,1053,525,481,455,1119,-1,-1],[-1,1389,1367,651,551,581,1245,1260,-1,1205,995,467,423,397,1061,-1,-1],[-1,-1,1364,1352,1372,1333,1242,1196,1274,1064,536,69,466,1130,-1,-1,-1],[-1,-1,-1,1378,1369,1330,173,1256,1234,518,51,448,1112,-1,-1,-1,-1],[-1,-1,-1,-1,1363,1383,1344,1134,606,1219,1239,1200,-1,-1,-1,-1,-1]]]
set_option maxRecDepth 200000 in
private def h3_f1_menus2 : List (List Nat) := [[],[],[],[],[],[5],[6],[7],[8],[26],[9],[5,10],[11],[6,12],[27],[7,28],[13],[5,8,15],[14],[],[6,29],[9,30],[31],[],[32],[11,33],[8,34],[6,12,16],[17],[],[18],[7,19,28],[9,20],[13,21],[6,22],[],[23],[14,24],[11,25],[],[],[5,6,12,29],[],[9,30],[8,27],[31],[],[],[6],[26,32],[13],[11,33],[],[5,8,15,34],[9],[6,7,12,16],[14],[17],[],[],[],[18],[6,8,29],[7,19,28],[11],[5,9,20,30],[],[13,21],[31],[6,12,22,26],[],[],[],[23],[27,32],[14,24],[6,9],[5,11,25,33],[],[],[8,34]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s1 : checkS1 h3_f1_pins 4096 558155 h3_f1_rows1 h3_f1_cols1 h3_f1_forbMs h3_f1_domMs h3_f1_bands1 h3_f1_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_gap1 : (decide (sumI h3_f1_rows1 + sumI h3_f1_cols1 + sumElem (fun b => b.mX + b.mY) h3_f1_bands1 - 4096 * (4 * (298863 + 1)) ≤ 558155)) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_dm : checkDomMasks h3_f1_domL h3_f1_domMs = true := by rfl
private theorem h3_f1_ok_domL : h3_f1_domL.length = 81 := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_nb : checkS2NoBands h3_f1_pins 1 h3_f1_rows2 h3_f1_cols2 h3_f1_domL h3_f1_bands2 h3_f1_menus2 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_b0 : (h3_f1_bands2.take 15).all (fun b => b.verify h3_f1_pins h3_f1_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_b1 : ((h3_f1_bands2.drop 15).take 11).all (fun b => b.verify h3_f1_pins h3_f1_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_b2 : (((h3_f1_bands2.drop 15).drop 11).take 2).all (fun b => b.verify h3_f1_pins h3_f1_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_b3 : ((((h3_f1_bands2.drop 15).drop 11).drop 2).take 2).all (fun b => b.verify h3_f1_pins h3_f1_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_b4 : (((((h3_f1_bands2.drop 15).drop 11).drop 2).drop 2).take 2).all (fun b => b.verify h3_f1_pins h3_f1_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_b5 : ((((((h3_f1_bands2.drop 15).drop 11).drop 2).drop 2).drop 2).take 2).all (fun b => b.verify h3_f1_pins h3_f1_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_s2_b6 : ((((((h3_f1_bands2.drop 15).drop 11).drop 2).drop 2).drop 2).drop 2).all (fun b => b.verify h3_f1_pins h3_f1_domL 1) = true := by rfl
private theorem h3_f1_ok_s2 : checkS2 h3_f1_pins 1 h3_f1_rows2 h3_f1_cols2 h3_f1_domL h3_f1_bands2 h3_f1_menus2 = true :=
  checkS2_of_parts h3_f1_ok_s2_nb (list_all_of_take_drop 15 _ h3_f1_ok_s2_b0 (list_all_of_take_drop 11 _ h3_f1_ok_s2_b1 (list_all_of_take_drop 2 _ h3_f1_ok_s2_b2 (list_all_of_take_drop 2 _ h3_f1_ok_s2_b3 (list_all_of_take_drop 2 _ h3_f1_ok_s2_b4 (list_all_of_take_drop 2 _ h3_f1_ok_s2_b5 h3_f1_ok_s2_b6))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f1_ok_tot2 : (decide (sumI h3_f1_rows2 + sumI h3_f1_cols2 + sumElem BandAny.margin h3_f1_bands2 < 1 * (4 * (298863 + 1)))) = true := by rfl
private theorem h3_f1_kill (q : Bij81) (ob : ObeysPins h3_f1_pins q.f) (hforb : ∀ i, i < 81 → (nthD h3_f1_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298863 + 1) :=
  kill_by_S1S2 h3_f1_ok_s1 (of_decide_eq_true h3_f1_ok_gap1) h3_f1_ok_dm h3_f1_ok_domL h3_f1_ok_s2 (of_decide_eq_true h3_f1_ok_tot2) (by decide) (by decide) q ob hforb

private def h3_f2_pins : List (Nat × Nat) := [(19,62),(23,18),(29,79),(35,72),(39,71),(47,80),(59,0),(71,8),(79,9)]
private def h3_f2_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h3_f2_rows1 : List Int := [60727364,63348804,64299076,66918679,65118276,68245803,65282116,68442409,63723817,73548534,49041915,81087137,50024955,73916922,79925178,80433642,46441340,89657948,49895721,94699520,78863622,74571364,47676584,107806720,70108553,76030275,80352402,90537698,42521085,144588800,44388861,87984008,79920622,73843001,84673422,192413696,49305897,76915715,81624485,147865600,60727364,99712108,60727364,83886597,93206557,63024767,60727364,193462272,65282116,89299918,67655977,85936013,60727364,96026344,73629820,96004622,70801705,60069925,60727364,235405312,60727364,61577253,92671629,88581447,73938246,100412129,60727364,83859963,68529791,102351918,60727364,225968128,60727364,66099237,94449323,87464443,73883735,102345668,60727364,164249600,80470585]
private def h3_f2_cols1 : List Int := [0,25753658,-277875,-13787976,-17899709,-13787976,-152649,26129335,0,0,-9143727,-29484914,-39885079,-42981655,-39885079,-29477564,-9077646,26230371,0,-29486751,-45816087,-53239876,-55418948,-53239876,-45816087,-29427607,6004,-13787976,-39885079,-53239876,-58073156,-59400260,-58073156,-53239876,-39885079,-13598307,-17851090,-42981655,-55418948,-59400260,-60727364,-59400260,-55418948,-42981655,-17600639,-13678166,-39885079,-53239876,-58073156,-59400260,-58073156,-53239876,-39885079,-13353870,-46675,-29486751,-45816087,-53239876,-55418948,-53239876,-45816087,-29427607,0,26052433,-9143727,-29484914,-39885079,-42981655,-39885079,-29477564,-9077646,0,0,25894687,-125225,-13771853,-17883585,-13771853,0,0,0]
set_option maxRecDepth 200000 in
private def h3_f2_bands1 : List Band1 := [⟨6,8192,(-52),(-58),[5,11,17,41,53,65,77],[59,71,35,29,47,23],[[16123,2242389,1962538,2242389,2045781,2242389,2045781,2242389,0],[0,568246,823476,1861259,1861259,2141110,1600435,2141110,1944502],[615773,615773,615773,422243,0,615773,662866,695634,719180],[4364889,4364889,3750870,1382064,0,1042134,3559411,4444750,4468297],[3194997,3194997,3194997,0,3194997,3194997,3242090,3153002,3298404],[4104719,4104719,3705086,1115554,0,1021867,3659688,4184580,4208126],[4742372,4742372,4080595,999543,0,905856,3641981,4822233,4845779]],[[250450,2328727,1953219,2328727,2328727,2328727,2328727,2328727,0],[0,790361,1307347,2649590,3009387,3698166,3322658,3870008,3870008],[688649,658676,688649,557708,0,486325,688649,688649,616653],[4500164,4500164,3646733,1118635,0,1311076,3719876,4500164,4500164],[4309784,4309784,3750085,1285101,0,1115415,4277016,4309784,4309784],[4217522,4217522,3625055,996263,0,1312795,3871831,4217522,4217522],[4538143,4538143,3683532,950923,0,1005979,3481622,4538143,4538143]],[[0],[16123,2242389,1962538,2242389,2045781,2242389,2045781,2242389,0],[16123,2242389,2810635,3065865,4103648,4103648,4383499,4103648,4383499,4186891,4383499,4186891,4383499,4186891,4383499,4186891,1944502],[631896,2858162,3426408,3681638,4719421,4719421,4999272,4999272,4999272,4999272,4999272,4999272,5046365,5079133,5102679,5079133,5102679,5079133,5102679,5079133,5102679,5079133,5102679,4906071,2663682],[4996785,7223051,7791297,8046527,9084310,9084310,9364161,9364161,9364161,9364161,9364161,9364161,9411254,9444022,9467569,9467569,9467569,9467569,9467569,9491115,9523883,9547430,9570976,9547430,9570976,9547430,9570976,9547430,9570976,9547430,9570976,9374368,7131979],[8191782,10418048,10986294,11241524,12279307,12279307,12559158,12559158,12559158,12559158,12559158,12559158,12606251,12639019,12662566,12662566,12662566,12662566,12662566,12686112,12718880,12742427,12765973,12765973,12765973,12765973,12765973,12789520,12822287,12845834,12869380,12845834,12869380,12845834,12869380,12845834,12869380,12845834,12869380,12672772,10430383],[12296501,14522767,15091013,15346243,16384026,16384026,16663877,16663877,16663877,16663877,16663877,16663877,16710970,16743738,16767285,16767285,16767285,16767285,16767285,16790831,16823599,16847146,16870692,16870692,16870692,16870692,16870692,16903460,16927007,16950553,16974099,16974099,16974099,16974099,16974100,17006867,17030414,17053960,17077506,17053960,17077506,17053960,17077506,17053960,17077506,17053960,17077506,16880898,14638509],[17038873,19265139,19833385,20088615,21126398,21126398,21406249,21406249,21406249,21406249,21406249,21406249,21453342,21486110,21509657,21509657,21509657,21509657,21509657,21533203,21565971,21589518,21613064,21613064,21613064,21613064,21613064,21645832,21669379,21692925,21716471,21716471,21716471,21716471,21725693,21749240,21772786,21796332,21819878,21819878,21819878,21819878,21829100,21852647,21876193,21899739,21923285,21899739,21923285,21899739,21923285,21899739,21923285,21899739,21923285,21726677,19484288]],[[0],[250450,2328727,1953219,2328727,2328727,2328727,2328727,2328727,0],[250450,2328727,3119088,3636074,4978317,5338114,6026893,5651385,6198735,6198735,6198735,6198735,6198735,6198735,6198735,6198735,3870008],[939099,3017376,3807737,4324723,5666966,6026763,6715542,6685569,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6887384,6815388,4486661],[5439263,7517540,8307901,8824887,10167130,10526927,11215706,11215706,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11387548,11315552,8986825],[9749047,11827324,12617685,13134671,14476914,14836711,15525490,15525490,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15697332,15625336,13296609],[13966569,16044846,16835207,17352193,18694436,19054233,19743012,19743012,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19914854,19842858,17514131],[18504712,20582989,21373350,21890336,23232579,23592376,24281155,24281155,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24452997,24381001,22052274]],21613064,24452997⟩,⟨8,16384,(-44),(-32),[7,15,31,55,63],[71,79,39,47,23],[[16124,2045782,1527007,2045782,1849174,2045782,1527007,2045782,0],[221285,99093,141895,155749,141895,0,114680,0,141895],[444834,430980,160748,430980,0,430980,169583,351590,365444],[248290,0,192556,182754,168900,127020,192556,127020,192556],[317456,303602,238066,303602,0,303602,238066,224212,238066]],[[250451,2328728,2192143,2328728,2132120,2328728,2192143,2328728,0],[18505,0,18505,0,37010,0,37010,37010,37010],[409031,390526,218748,409031,0,409031,216607,409031,427536],[1817748,1817748,1836253,0,1817748,77824,1836253,1633501,1836253],[65536,47031,47031,65536,0,65536,0,65536,84041]],[[0],[16124,2045782,1527007,2045782,1849174,2045782,1527007,2045782,0],[237409,2267067,2144875,2267067,2201531,2267067,2201531,2267067,2201531,2187677,2201531,2187677,2045782,2187677,2045782,2187677,141895],[682243,2711901,2698047,2711901,2698047,2711901,2698047,2711901,2698047,2632511,2698047,2632511,2698047,2632511,2618657,2632511,2618657,2553121,2618657,2553121,2618657,2553121,2539267,2553121,507339],[930533,2960191,2946337,2960191,2946337,2960191,2946337,2960191,2946337,2904457,2946337,2904457,2946337,2904457,2890603,2904457,2890603,2825067,2890603,2825067,2890603,2825067,2811213,2825067,2811213,2745677,2811213,2745677,2811213,2745677,2731823,2745677,699895],[1247989,3277647,3263793,3277647,3263793,3277647,3263793,3277647,3263793,3249939,3263793,3249939,3263793,3249939,3208059,3249939,3208059,3249939,3208059,3194205,3208059,3194205,3128669,3194205,3128669,3194205,3128669,3114815,3128669,3114815,3049279,3114815,3049279,3114815,3049279,3035425,3049279,2983743,2969889,2983743,937961]],[[0],[250451,2328728,2192143,2328728,2132120,2328728,2192143,2328728,0],[268956,2347233,2328728,2347233,2328728,2365738,2328728,2365738,2365738,2365738,2365738,2365738,2365738,2365738,2365738,2365738,37010],[677987,2756264,2737759,2756264,2756264,2774769,2756264,2774769,2774769,2774769,2774769,2774769,2774769,2793274,2774769,2793274,2793274,2793274,2793274,2793274,2793274,2793274,2793274,2793274,464546],[2495735,4574012,4574012,4592517,4574012,4592517,4592517,4611022,4592517,4611022,4611022,4611022,4611022,4611022,4611022,4629527,4611022,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,4629527,2300799],[2561271,4639548,4639548,4658053,4639548,4658053,4658053,4676558,4658053,4676558,4676558,4676558,4676558,4676558,4676558,4695063,4676558,4695063,4695063,4695063,4695063,4695063,4695063,4713568,4695063,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,4713568,2384840]],3128669,4676558⟩,⟨9,24576,(-56),(-56),[8,17,26,44,53,62,80],[71,35],[[16124,3422038,3270611,3422038,3422038,3422038,3270611,3422038,0],[153936,2509,133128,119256,119256,0,133128,119256,126192],[247104,95677,0,226296,233232,134928,79223,4834,219360],[1285189,936500,1278253,606326,0,512639,1264381,792680,1257445],[4477734,4463862,3802085,4456926,0,1293324,3566931,4443054,4449990],[894153,203252,887217,529177,0,398212,873345,376355,866409],[126048,27744,6936,105240,112176,13872,593,0,98304]],[[250451,3704984,3594267,3704984,3704984,3704984,3594267,3704984,0],[34143,0,34143,0,0,0,34143,0,0],[278488,53039,0,278488,278488,278488,50250,244345,278488],[1257446,1164158,1257446,633609,0,758835,1257446,1223303,1257446],[628993,628993,530689,530689,628993,628993,0,628993,628993],[866409,768105,866409,459403,0,531638,866409,789839,866409],[281360,121200,183056,281360,281360,281360,0,204790,281360]],[[0],[16124,3422038,3270611,3422038,3422038,3422038,3270611,3422038,0],[170060,3575974,3424547,3575974,3575974,3575974,3555166,3575974,3541294,3555166,3555166,3555166,3548230,3555166,3541294,3548230,126192],[417164,3823078,3671651,3823078,3823078,3823078,3802270,3823078,3809206,3809206,3802270,3809206,3795334,3802270,3788398,3795334,3781462,3788398,3774526,3781462,3767590,3774526,3760654,3767590,345552],[1702353,5108267,4956840,5108267,5108267,5108267,5101331,5108267,5094395,5101331,5087459,5094395,5080523,5087459,5073587,5080523,5066651,5073587,5059715,5066651,5052779,5059715,5045843,5052779,5038907,5045843,5031971,5038907,5025035,5031971,5018099,5025035,1602997],[6180087,9586001,9572129,9586001,9586001,9586001,9579065,9586001,9572129,9579065,9565193,9572129,9558257,9565193,9551321,9558257,9544385,9551321,9537449,9544385,9530513,9537449,9523577,9530513,9516641,9523577,9509705,9516641,9502769,9509705,9495833,9502769,9488897,9495833,9481961,9488897,9475025,9481961,9468089,9475025,6052987],[7074240,10480154,10466282,10480154,10480154,10480154,10473218,10480154,10466282,10473218,10459346,10466282,10452410,10459346,10445474,10452410,10438538,10445474,10431602,10438538,10424666,10431602,10417730,10424666,10410794,10417730,10403858,10410794,10396922,10403858,10389986,10396922,10383050,10389986,10376114,10383050,10369178,10376114,10362242,10369178,10355306,10362242,10348370,10355306,10341434,10348370,10334498,10341434,6919396],[7200288,10606202,10592330,10606202,10606202,10606202,10599266,10606202,10592330,10599266,10585394,10592330,10578458,10585394,10571522,10578458,10564586,10571522,10557650,10564586,10550714,10557650,10543778,10550714,10536842,10543778,10529906,10536842,10522970,10529906,10516034,10522970,10509098,10516034,10502162,10509098,10495226,10502162,10488290,10495226,10481354,10488290,10474418,10481354,10467482,10474418,10460546,10467482,10453610,10460546,10446674,10453610,10439738,10446674,10432802,10439738,7017700]],[[0],[250451,3704984,3594267,3704984,3704984,3704984,3594267,3704984,0],[284594,3739127,3704984,3739127,3739127,3739127,3739127,3739127,3704984,3739127,3739127,3739127,3704984,3739127,3704984,3704984,0],[563082,4017615,3983472,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,4017615,3983472,4017615,3983472,3983472,278488],[1820528,5275061,5240918,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5275061,5240918,5275061,5240918,5240918,1535934],[2449521,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5904054,5869911,5869911,2164927],[3315930,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6770463,6736320,6736320,3031336],[3597290,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7051823,7017680,7017680,3312696]],10522970,7051823⟩,⟨10,16384,(-20),(-18),[9,49,69],[59,79,29,39,19],[[16124,921059,936638,728126,937353,728126,936638,921059,0],[715574,731153,383812,709655,0,627588,283521,758897,694076],[495829,431009,234401,65536,0,65536,262144,458752,474331]],[[250451,1220844,1234585,968766,1220299,968766,1227235,1161699,0],[568300,582042,516506,567756,0,574692,509156,522897,574147],[270038,321288,124680,59144,65536,0,65536,262144,275885]],[[0],[16124,921059,936638,728126,937353,728126,936638,921059,0],[731698,1636633,1652212,1667791,1652927,1668506,1652212,1667791,1679956,1695535,1630714,1696250,1631429,1695535,1679956,1615135,694076],[1227527,2132462,2148041,2163620,2148756,2164335,2148041,2163620,2175785,2191364,2126544,2192079,2127259,2191364,2175785,2142122,2154287,2169866,2155002,2170581,2154287,2169866,2154287,2089466,1168407]],[[0],[250451,1220844,1234585,968766,1220299,968766,1227235,1161699,0],[818751,1789144,1802886,1816627,1788600,1802341,1795536,1809277,1743741,1794991,1808732,1801927,1794446,1750132,1801382,1735846,574147],[1088789,2059182,2110432,2124174,2137915,2109888,2123629,2116824,2130565,2065030,2116279,2130020,2123215,2115734,2071421,2122670,2057135,2070876,2084617,2077812,2070331,2063526,2077267,2011731,850032]],2126544,2065030⟩,⟨11,40960,(-56),(-56),[10,21,32,43,54,65,76],[],[[16124,7780182,8140630,8142468,8142468,8142468,8140630,7780182,0],[0,482589,482589,326099,480751,326099,482589,482589,228313],[154667,392820,344700,278646,0,168836,344700,392820,138544],[966659,622883,27180,966659,773364,966659,0,867320,966659],[16124,867971,867971,757764,331780,757764,867971,867971,0],[163840,163840,0,0,0,0,0,163840,163840],[16124,765993,765993,557481,602153,557481,765993,765993,0]],[[250451,8063128,8425414,8427251,8425414,8427251,8425414,8063128,0],[0,470808,468970,463458,461620,204093,461620,459782,21759],[134613,373310,316417,258592,83620,313647,364123,362285,0],[931563,608847,95190,926050,873604,922375,0,576477,916863],[250451,782241,780404,612889,614726,612889,773053,723096,0],[173027,171190,7350,1837,0,1837,0,160165,158327],[250451,1056288,1054451,788632,885098,883261,1047101,997144,0]],[[0],[16124,7780182,8140630,8142468,8142468,8142468,8140630,7780182,0],[16124,7780182,8262771,8623219,8625057,8625057,8625057,8625057,8623219,8625057,8625057,8625057,8625057,8623219,8368943,8008495,228313],[170791,7934849,8417438,8777886,9016039,9017877,9017877,9017877,9017877,9016039,9017877,9017877,9017877,9017877,9017877,9016039,9017877,9017877,9017877,9017877,9016039,8761763,8507487,8147039,366857],[1137450,8901508,9384097,9744545,9982698,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9984536,9982698,9728422,9474146,9113698,1333516],[1153574,8917632,9769479,10252068,10612516,10850669,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10852507,10850669,10596393,10342117,9981669,9113698,1333516],[1317414,9081472,9933319,10415908,10776356,11014509,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11016347,11014509,10760233,10505957,10145509,9277538,1497356],[1333538,9097596,9949443,10699312,11181901,11542349,11780502,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11782340,11780502,11526226,11271950,10911502,10145509,9277538,1497356]],[[0],[250451,8063128,8425414,8427251,8425414,8427251,8425414,8063128,0],[250451,8063128,8533936,8896222,8898059,8896222,8898059,8896222,8894384,8888872,8887034,8888871,8887034,8885196,8522910,8084887,21759],[385064,8197741,8668549,9030835,9269532,9271369,9269532,9271369,9269532,9267694,9262182,9260345,9262182,9260345,9258507,9256669,9251157,9252994,9251157,9249319,9247481,8885196,8522910,8084887,21759],[1316627,9129304,9600112,9962398,10201095,10202932,10201095,10202932,10201095,10199257,10197419,10195582,10193745,10191908,10190070,10188232,10186395,10184557,10182720,10180882,10179045,10177208,10175370,10173532,10171694,10169857,10168020,10166182,10164344,9802059,9439773,9001750,938622],[1567078,9379755,9911545,10382353,10744639,10983336,10985173,10983336,10985173,10983336,10981499,10979661,10977823,10975986,10974149,10972312,10970474,10968636,10966799,10964961,10963124,10961286,10959449,10957612,10955774,10953936,10952098,10950261,10948424,10946586,10944748,10942910,10941073,10939235,10937397,10887440,10525155,10162869,9724846,9001750,938622],[1740105,9552782,10084572,10555380,10917666,11156363,11158200,11156363,11158200,11156363,11154526,11152689,11150851,11149013,11147176,11145339,11143502,11141664,11139826,11137989,11136151,11134314,11132477,11130639,11128802,11126964,11125126,11123289,11121451,11119614,11117777,11115939,11114101,11112263,11110426,11108589,11106751,11104913,11103075,11101238,11099400,11097562,11095724,11045767,10683482,10321196,9883173,9160077,1096949],[1990556,9803233,10609070,11140860,11611668,11973954,12212651,12214488,12212651,12214488,12212651,12210814,12208977,12207140,12205302,12203464,12201627,12199790,12197953,12196115,12194277,12192440,12190603,12188765,12186928,12185090,12183253,12181415,12179578,12177740,12175903,12174065,12172228,12170390,12168552,12166715,12164878,12163040,12161202,12159364,12157527,12155690,12153852,12152014,12150176,12148339,12146501,12144663,12142825,12092868,12042911,11680626,11318340,10880317,10157221,9160077,1096949]],11782340,12179578⟩,⟨12,16384,(-12),(-16),[11],[59,71,35,47,23],[[2359296,1638400,1048576,589824,262144,65536,0,65536,262144]],[[4194304,3211264,2359296,1638400,1048576,589824,262144,65536,0]],[[0],[2359296,1638400,1048576,589824,262144,65536,0,65536,262144]],[[0],[4194304,3211264,2359296,1638400,1048576,589824,262144,65536,0]],0,0⟩,⟨13,49152,(-48),(-48),[12,25,38,51,64,77],[],[[16124,7550806,7780182,7683716,7683716,7683716,7780182,7550806,0],[357291,585604,585604,126562,573565,0,585604,585604,585604],[899173,1128549,617119,508022,0,398212,480129,1128549,746524],[999043,0,420012,999043,790687,999043,392832,244436,999043],[16123,744249,744249,547641,547641,547641,744249,744249,0],[983040,983040,393216,196608,0,196608,786432,983040,983040]],[[250451,7833752,8064966,7968499,7966662,7972174,8064966,7833752,0],[33646,101979,100141,3675,96466,0,92791,90953,89116],[658974,751765,471129,404348,0,459404,400959,740740,524360],[619235,557675,128901,613722,482226,610047,0,606372,604534],[250451,1023520,1021683,755864,830588,755864,1014333,964376,0],[984877,983040,393216,196608,0,196608,786432,972015,970177]],[[0],[16124,7550806,7780182,7683716,7683716,7683716,7780182,7550806,0],[373415,7908097,8137473,8365786,8365786,8269320,8353747,8365786,8365786,8365786,8365786,8269320,8365786,8365786,8365786,8136410,585604],[1272588,8807270,9036646,9266022,9494335,9494335,9397869,9482296,9494335,9494335,9494335,9494335,9397869,9494335,9494335,9494335,9494335,9494335,9397869,9494335,9494335,9494335,9264959,8882934,1332128],[2271631,9806313,10035689,10265065,10493378,10493378,10396912,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10493378,10264002,9881977,2331171],[2287754,9822436,10550562,10779938,11009314,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11237627,11008251,10626226,9881977,2331171],[3270794,10805476,11533602,11762978,11992354,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,12220667,11991291,11609266,10865017,3314211]],[[0],[250451,7833752,8064966,7968499,7966662,7972174,8064966,7833752,0],[284097,7867398,8098612,8166945,8165107,8068641,8161432,8166945,8165107,8155919,8161432,8064966,8157757,8155919,8154082,7922868,89116],[943071,8526372,8757586,8850377,8918710,8916872,8820406,8913197,8918710,8916872,8907685,8913197,8816731,8909522,8907685,8905847,8896659,8902172,8805706,8898497,8896659,8894822,8678442,8447228,613476],[1562306,9145607,9376821,9469612,9537945,9536107,9474547,9532432,9537945,9536107,9526920,9532432,9530594,9528757,9526920,9525082,9523244,9521407,9519569,9517732,9515894,9514057,9512219,9510381,9508544,9506706,9504869,9503031,9501194,9499356,9282976,9051762,1218010],[1812757,9396058,10169127,10400341,10493132,10561465,10559628,10557790,10555952,10561465,10559628,10557790,10555952,10554115,10552278,10550440,10548603,10546765,10544927,10543090,10541253,10539415,10537577,10535740,10533902,10532065,10530227,10528390,10526552,10524714,10522877,10521039,10519202,10517364,10515527,10513689,10463732,10247352,10016138,9051762,1218010],[2797634,10380935,11154004,11385218,11478009,11546342,11544505,11542668,11540830,11546342,11544505,11542668,11540830,11538992,11537155,11535318,11533480,11531643,11529805,11527967,11526130,11524293,11522455,11520618,11518780,11516942,11515105,11513268,11511430,11509592,11507755,11505917,11504080,11502242,11500405,11498567,11496729,11494892,11493054,11491217,11489379,11487542,11485704,11483866,11433909,11217529,10986315,10021939,2188187]],12220667,11518780⟩,⟨14,24576,(-40),(-40),[13,27,41,55,69],[],[[16124,808145,737707,529196,568966,529196,737707,808145,0],[1013701,795866,844960,774523,0,654992,725429,795866,866303],[398480,328042,229738,159301,0,39770,110207,208511,278949],[3409746,3339309,3268872,1022813,0,931612,3149341,3219778,3318082],[8426368,8355931,5494770,1917289,0,1837233,5359790,8236400,8306837]],[[250451,1051387,979112,713293,851912,713293,971762,992242,0],[468413,287220,341213,0,48735,0,236467,189066,209546],[252425,272905,128109,29805,908,0,1975,22454,42934],[3405897,3358496,3260192,3161888,0,3084064,3155446,3175926,3128525],[8448744,8469224,5591119,1941006,0,2000151,5525038,8218773,8239253]],[[0],[16124,808145,737707,529196,568966,529196,737707,808145,0],[1029825,1821846,1751408,1653105,1582668,1542897,1751408,1821846,1604011,1674448,1604010,1395499,1463137,1533574,1604011,1674448,866303],[1428305,2220326,2149888,2079450,1981148,1941377,2149888,2220326,2149888,2100795,2030357,1932054,1861617,1959919,2030357,2100795,2002490,1953397,1882959,1674448,1742086,1812523,1882960,1953397,1145252],[4838051,5630072,5559635,5489198,5418760,5351123,5559634,5630072,5559635,5538408,5467970,5397532,5299230,5369667,5467970,5538408,5467970,5418877,5348439,5250136,5179699,5278001,5348439,5418877,5320572,5271479,5201041,4992530,5060168,5130605,5201042,5271479,4463334],[13264419,14056440,13986003,13915566,13845129,13777491,13986002,14056440,13986003,13964776,13894339,13823901,13753463,13796035,13894338,13964776,13894339,13845245,13774808,13704370,13606067,13704370,13774808,13845245,13774808,13725714,13655276,13556973,13514401,13584839,13655277,13725714,13627410,13578316,13507878,13299367,13367005,13437442,13507879,13578316,12770171]],[[0],[250451,1051387,979112,713293,851912,713293,971762,992242,0],[718864,1519800,1447525,1392600,1320325,1181706,1440175,1460655,1312975,1333455,1188658,1040978,1208229,1228709,1181308,1201788,209546],[971289,1772225,1792705,1720430,1665505,1593230,1692600,1713080,1733560,1588764,1606360,1461564,1460655,1481134,1501614,1503589,1474693,1376389,1231593,1230684,1251163,1271643,1224242,1244722,252480],[4377186,5178122,5198602,5151201,5078926,5024001,5098497,5118977,5139457,5092056,5012257,4964856,4866552,4887031,4907511,4909486,4880590,4833189,4734885,4636581,4657060,4677540,4679515,4650619,4603218,4504914,4406610,4427089,4447569,4400168,4420648,4373247,3381005],[12825930,13626866,13647346,13667826,13620425,13548150,13547241,13567721,13588201,13608681,13561280,13481481,13434080,13335776,13356255,13376735,13378710,13349814,13302413,13204109,13105805,13126284,13146764,13148739,13119843,13072442,12974138,12875834,12896313,12916793,12918768,12889872,12842471,12744167,12645863,12666342,12686822,12639421,12659901,12612500,11620258]],13606067,13105805⟩,⟨15,32768,(-24),(-26),[14,44,74],[59,29],[[430992,268869,281617,170591,257147,0,281617,299920,414868],[282627,120504,130910,131072,0,114949,133252,264324,157721],[1284864,1153792,1153954,508022,0,398212,1135489,1153792,1159958]],[[321181,190109,195956,0,195956,0,188606,125901,70731],[195280,125225,256297,125225,70055,0,131072,0,131072],[1120528,1050472,1181544,459404,0,459404,1056319,811300,1056319]],[[0],[430992,268869,281617,170591,257147,0,281617,299920,414868],[713619,551496,564244,562064,539774,545941,564244,695316,697495,545941,545778,545940,414869,545941,564244,679192,572589],[1998483,1867411,1867573,1846928,1824638,1830805,1849108,1980180,1982359,1851287,1851449,1830804,1699733,1830805,1849108,1964056,1857453,1833146,1726543,1705898,1699733,1814681,1832984,1839150,1732547]],[[0],[321181,190109,195956,0,195956,0,188606,125901,70731],[516461,446406,577478,446406,452253,321181,452253,321181,452253,382198,327028,195956,327028,256973,319678,256973,201803],[1636989,1566934,1698006,1627950,1759022,1627950,1633797,1502725,1633797,1502726,1633797,1563742,1508572,1377501,1508572,1438517,1508572,1438517,1383347,1313292,1383347,1313292,1375997,1313292,1258122]],1699733,1377501⟩,⟨16,32768,(-22),(-24),[15,31,63],[79,47],[[258297,127225,68030,0,128424,45939,95246,226318,321564],[258296,190266,68030,0,95245,226317,95245,193139,321563],[258297,190267,59195,0,95246,226318,95246,193140,321563]],[[305328,174256,140691,0,126179,0,111666,78102,97154],[227227,193662,160097,179150,48078,164637,33565,0,116560],[227227,193662,212715,179150,48078,164637,131072,0,116560]],[[0],[258297,127225,68030,0,128424,45939,95246,226318,321564],[516593,448563,326327,258297,386720,484614,353542,484614,579860,511830,389594,321564,452635,547881,419457,547881,643127],[774890,706860,638830,516594,645017,742911,674881,742911,838157,770127,710932,579861,710932,806178,738148,806178,901424,833394,774199,645775,774199,869445,741021,869444,964690]],[[0],[305328,174256,140691,0,126179,0,111666,78102,97154],[532555,498990,465425,484478,353406,469965,338893,305329,421888,290816,257252,276304,242739,261791,228226,194662,213714],[759782,726217,745270,711705,678140,697193,663628,682680,649115,615550,634603,601038,469967,586525,552960,474506,538448,407377,426429,392864,359299,378351,344786,311222,330274]],579861,469967⟩,⟨17,65536,(-32),(-32),[16,33,50,67],[],[[16124,8468310,9220136,9223811,9170179,9223811,9220136,8468310,0],[0,482864,429231,432906,495312,498987,495312,498987,0],[16124,2275158,2271483,2275158,2111318,2275158,2271483,2275158,0],[265819,246020,0,262144,0,218415,0,262144,265819]],[[250451,8751256,9453125,9456800,9453125,9456800,9453125,8751256,0],[191306,572083,575758,572083,568408,572083,568408,572083,0],[250451,2558104,1971955,2558104,2394264,2558104,1971955,2558104,0],[265819,110525,0,262144,258469,262144,0,103589,135294]],[[0],[16124,8468310,9220136,9223811,9170179,9223811,9220136,8468310,0],[16124,8468310,9220136,9703000,9706675,9653043,9715448,9719123,9722798,9719123,9722798,9719123,9722798,9719123,9220136,8468310,0],[32248,8484434,10743468,11495294,11978158,11981833,11978158,11990606,11994281,11997956,11994281,11997956,11994281,11997956,11994281,11997956,11994281,11997956,11994281,11997956,11994281,11495294,10743468,8468310,0],[298067,8750253,11009287,11761113,12243977,12247652,12243977,12256425,12260100,12263775,12260100,12263775,12260100,12263775,12260100,12263775,12260100,12263775,12260100,12263775,12260100,12263775,12260100,12263775,12260100,12263775,12260100,12263775,12260100,11761113,11009287,8734129,265819]],[[0],[250451,8751256,9453125,9456800,9453125,9456800,9453125,8751256,0],[441757,8942562,9644431,10025208,10028883,10032558,10028883,10032558,10028883,10025208,10028883,10025208,10028883,10025208,9453125,8751256,0],[692208,9193013,11500666,12202535,12583312,12586987,12590662,12586987,12590662,12586987,12590662,12586987,12590662,12586987,12590662,12586987,12583312,12586987,12583312,12586987,12583312,12011229,11309360,8751256,0],[958027,9458832,11766485,12468354,12849131,12852806,12856481,12852806,12856481,12852806,12856481,12852806,12856481,12852806,12856481,12852806,12849131,12852806,12849131,12852806,12849131,12845456,12849131,12845456,12849131,12845456,12718606,12722281,12718606,12146523,11444654,8886550,135294]],12260100,12849131⟩,⟨18,24576,(-16),(-16),[17,53],[71,35],[[228313,294912,393216,491520,393216,294912,196608,98304,0],[491520,393216,294912,196608,98304,0,98304,196608,263207]],[[96054,194358,321834,420138,518442,491520,196608,98304,0],[518442,420138,125226,26922,0,98304,196608,294912,422388]],[[0],[228313,294912,393216,491520,393216,294912,196608,98304,0],[719833,786432,884736,983040,884736,786432,688128,589824,491520,589824,688128,754727,656423,558119,459815,361511,263207]],[[0],[96054,194358,321834,420138,518442,491520,196608,98304,0],[614496,712800,840276,938580,1036884,1009962,911658,616746,518442,616746,744222,842526,940830,913908,618996,520692,422388]],491520,518442⟩,⟨19,73728,(-32),(-32),[18,37,56,75],[],[[16124,7550806,7812950,7716484,7812950,7716484,7812950,7550806,0],[314411,365019,314411,3475,314411,0,314411,365019,314411],[16124,1357654,1133790,1357654,1062742,1357654,1133790,1357654,0],[244303,294912,123614,237604,0,294912,13103,294912,244303]],[[250451,7833752,8161432,8064965,8095896,8064965,8161432,7833752,0],[87262,87914,87262,22378,87262,22378,87262,87914,0],[250451,1640600,1414899,1640600,1345688,1640600,1407549,1640600,0],[117875,118527,117875,118527,117875,118527,0,111591,117875]],[[0],[16124,7550806,7812950,7716484,7812950,7716484,7812950,7550806,0],[330535,7865217,8127361,8177969,8127361,8177969,8127361,8177969,8127361,8177969,8127361,8177969,8127361,8177969,8127361,7865217,314411],[346659,7881341,9222871,9485015,9535623,9485015,9535623,9485015,9535623,9485015,9535623,9485015,9535623,9485015,9535623,9485015,9535623,9485015,9535623,9485015,9535623,9485015,9222871,7865217,314411],[590962,8125644,9467174,9729318,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9830535,9779927,9729318,9467174,8109520,558714]],[[0],[250451,7833752,8161432,8064965,8095896,8064965,8161432,7833752,0],[337713,7921014,8248694,8249346,8248694,8183810,8248694,8249346,8248694,8249346,8248694,8183810,8248694,8249346,8161432,7833752,0],[588164,8171465,9561614,9889294,9889946,9889294,9889946,9889294,9889946,9889294,9889946,9889294,9889946,9889294,9889946,9889294,9889946,9889294,9889946,9889294,9889946,9802032,9474352,7833752,0],[706039,8289340,9679489,10007169,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10008473,10007821,10007169,10007821,9919907,9592227,7951627,117875]],9779927,10007821⟩,⟨20,32768,(-4),0,[],[59,79,39,19],[],[],[[0]],[[0]],(-524288),0⟩,⟨21,49152,(-24),(-24),[20,41,62],[],[[935491,760038,526152,202089,289915,0,526152,722760,919368],[842184,666731,324062,0,87826,284434,432844,629452,717278],[754358,714729,372060,175452,0,196608,393216,541626,629452]],[[825681,576082,379474,0,228724,0,392564,516937,575230],[596957,552414,302815,196608,0,33972,230580,427188,551561],[596958,605405,446207,196608,0,124374,320982,517590,551562]],[[0],[935491,760038,526152,202089,289915,0,526152,722760,919368],[1777675,1602222,1426769,1192883,1132099,1219925,1368336,1564944,1761552,1586099,1243430,919368,1007194,1203802,1352212,1548820,1636646],[2532033,2492404,2316951,2141498,1907612,1974283,2170891,2319302,2515910,2476281,2300828,1958159,1761552,1958160,2154768,2303178,2391004,2351375,2008706,1812098,1745428,1942036,2090446,2178272,2266098]],[[0],[825681,576082,379474,0,228724,0,392564,516937,575230],[1422638,1378095,1128496,1022289,825681,859653,1056261,1252869,1377242,1127644,931035,771838,780285,819752,944125,1068498,1126791],[2019596,2028043,1983500,1824302,1627694,1547012,1743620,1940228,1974200,1982647,1823449,1573851,1377243,1573851,1770459,1894832,1928804,1732196,1572998,1323400,1337342,1461715,1586088,1644381,1678353]],1761552,1377243⟩,⟨22,40960,(-24),(-24),[21,43,65],[],[[656907,576310,412470,163840,0,163840,412470,576310,412470],[592434,572117,408277,244437,163840,0,163840,327680,576310],[656907,408277,244437,80597,0,64473,228313,392153,412470]],[[732799,620754,456914,0,143643,259364,456914,572634,460589],[589156,425316,261476,112045,0,115720,231440,391605,279560],[473436,589156,425316,261476,112045,0,115720,279560,428991]],[[0],[656907,576310,412470,163840,0,163840,412470,576310,412470],[1249341,1229024,1148427,984587,820747,756274,1004904,1168744,1233217,1152620,988780,740150,576310,740150,988780,1152620,988780],[1906248,1885931,1805334,1641494,1477654,1413181,1661811,1825651,1890124,1809527,1645687,1397057,1233217,1397057,1645687,1809527,1645687,1565090,1401250,1152620,1217093,1380933,1544773,1565090,1401250]],[[0],[732799,620754,456914,0,143643,259364,456914,572634,460589],[1321955,1209910,1046070,882230,732799,848520,1046070,1161790,1049745,900314,736474,572634,688354,848519,964239,852194,740149],[1795391,1911111,1799066,1635226,1471386,1321956,1519506,1635226,1750946,1638901,1489470,1325630,1161790,1325630,1475061,1590781,1478736,1329305,1165465,1001625,1128079,1277510,1393230,1281185,1169140]],1233217,1161790⟩,⟨23,90112,(-24),(-24),[22,45,68],[],[[16123,8238933,8633987,8688600,8459224,8688600,8633987,8238933,0],[16124,3651414,3509419,3564032,3596800,3564032,3509419,3651414,0],[16124,2045782,1663488,1958400,1761792,1958400,1663488,2045782,0]],[[250451,8521880,8916933,8971546,8742170,8971546,8916933,8521880,0],[250451,3934360,3792366,3846979,3879747,3846979,3792366,3934360,0],[250451,2328728,1968280,2241347,2044739,2241347,1968280,2328728,0]],[[0],[16123,8238933,8633987,8688600,8459224,8688600,8633987,8238933,0],[32247,8255057,11890347,12285401,12340014,12198019,12340014,12285401,12252632,12285401,12340014,12198019,12340014,12285401,11890347,8238933,0],[48371,8271181,11906471,13936129,14331183,14385796,14243801,14385796,14331183,14298414,14331183,14385796,14243801,14385796,14331183,14298414,14331183,14385796,14243801,14385796,14331183,13936129,11890347,8238933,0]],[[0],[250451,8521880,8916933,8971546,8742170,8971546,8916933,8521880,0],[500902,8772331,12456240,12851293,12905906,12763912,12905906,12851293,12818525,12851293,12905906,12763912,12905906,12851293,12456240,8521880,0],[751353,9022782,12706691,14784968,15180021,15234634,15092640,15234634,15180021,15147253,15180021,15234634,15092640,15234634,15180021,15147253,15180021,15234634,15092640,15234634,15180021,14784968,12456240,8521880,0]],14243801,15092640⟩,⟨24,32768,(-4),8,[],[71,47,23],[],[],[[0]],[[0]],(-524288),(-2097152)⟩,⟨25,81920,(-24),(-24),[24,49,74],[],[[16124,1587030,1259350,1493750,1231606,1493750,1259350,1587030,0],[355424,121024,262144,27744,262144,0,327680,93280,355424],[683104,420960,655360,327680,0,327680,655360,420960,655360]],[[250451,1869976,1635576,1776696,1514552,1776696,1542296,1869976,0],[334616,100216,157814,6936,148057,0,39938,93280,241336],[662296,514239,655360,327680,0,327680,655360,420960,655360]],[[0],[16124,1587030,1259350,1493750,1231606,1493750,1259350,1587030,0],[371548,1942454,1708054,1849174,1614774,1849174,1614774,1942454,1708054,1942454,1614774,1849174,1587030,1914710,1680310,1942454,355424],[1054652,2625558,2391158,2597814,2363414,2532278,2297878,2625558,2391158,2625558,2363414,2597814,2270134,2597814,2363414,2625558,2363414,2597814,2270134,2570070,2335670,2597814,2363414,2597814,1010784]],[[0],[250451,1869976,1635576,1776696,1514552,1776696,1542296,1869976,0],[585067,2204592,1970192,2111312,1876912,2111312,1876912,2204592,1970192,2111312,1876912,2018033,1869976,2018032,1963256,2111312,241336],[1247363,2866888,2718831,2859952,2625552,2773608,2625551,2866888,2718831,2859952,2625552,2766672,2532272,2859952,2625552,2859952,2625552,2766672,2532272,2673393,2618616,2766672,2618616,2766672,896696]],2270134,2532272⟩,⟨26,49152,(-24),(-24),[25,51,77],[],[[1179648,983040,393216,196608,0,180485,393216,983040,935212],[999164,1030869,441045,244437,47829,0,196608,786432,983040],[1179648,983040,393216,196608,0,180484,377092,966916,935211]],[[1244580,1150846,561022,0,267005,3675,561022,1102727,938659],[1047908,950499,360675,164067,0,167742,364350,835721,738312],[1208514,1376256,786432,196608,0,196608,524956,1066660,1164069]],[[0],[1179648,983040,393216,196608,0,180485,393216,983040,935212],[2178812,2210517,2013909,1424085,1227477,1179649,1392380,1982204,2162688,1966081,1376257,1179649,983041,1179648,1769472,1966080,1918252],[3358460,3390165,3193557,2996949,2407125,2359297,2572028,3161852,3342336,3145729,2949121,2359297,2162689,2359296,2949120,3145728,3097900,2901292,2311468,2114860,2146564,2736388,2932996,2901291,2853463]],[[0],[1244580,1150846,561022,0,267005,3675,561022,1102727,938659],[2292488,2198754,2101345,1511521,1314913,1412322,1608930,2150635,2053226,1889158,1299334,1102727,1270469,1467077,1938448,1841039,1676971],[3501002,3668744,3575010,3477601,2887777,2691169,2817444,3359149,3526891,3429482,3265414,2675590,2478983,2675591,3217295,3314704,3217295,3053227,2463403,2337129,2533737,3005108,3102517,3005108,2841040]],2162689,2478983⟩,⟨27,73728,(-24),(-24),[26,53,80],[],[[592288,498980,374136,79224,93308,0,294912,589824,603908],[498980,513064,218152,93307,0,14084,308996,603908,510600],[592287,498980,288569,79223,93307,0,294912,526723,603908]],[[594653,464233,294912,0,130420,0,237311,213782,344202],[464233,594653,299741,130420,0,130420,106891,344202,213782],[594654,356518,61606,0,130421,0,237312,213783,344203]],[[0],[592288,498980,374136,79224,93308,0,294912,589824,603908],[1091268,1105352,1012044,887200,592288,606372,901284,1196196,1102888,1116972,884736,697216,603908,898820,1193732,1207816,1114508],[1683555,1697639,1604332,1511024,1386180,1198659,1493571,1788483,1695176,1709260,1615952,1491108,1196196,1491108,1786019,1800104,1706796,1720880,1488644,1301124,1488644,1720455,1797640,1811724,1718416]],[[0],[594653,464233,294912,0,130420,0,237311,213782,344202],[1058886,1189306,1058886,889565,594653,725073,701544,938855,808435,938855,643943,474622,344202,581513,557984,688404,557984],[1653540,1783960,1653540,1484219,1246083,1319727,1296198,1533509,1403089,1533509,1403089,1233768,938856,1176167,1152638,1283058,1152638,1283058,988146,818825,795296,925716,902187,1032607,902187]],1196196,938856⟩,⟨28,49152,(-16),(-16),[27,55],[],[[5251,201859,447800,310836,507444,310836,393216,196608,0],[507444,310836,114228,196608,0,196608,59644,251954,502193]],[[0,196608,458092,634221,93314,634221,437613,228681,32073],[602148,393216,196608,0,196608,0,176129,372737,634221]],[[0],[5251,201859,447800,310836,507444,310836,393216,196608,0],[512695,709303,955244,818280,1014888,818280,900660,704052,507444,704052,949993,813029,1009637,813029,895409,698801,502193]],[[0],[0,196608,458092,634221,93314,634221,437613,228681,32073],[602148,798756,1060240,1236369,1027437,1236369,1039761,830829,634221,830829,1092313,1268442,1006958,1268442,1071834,862902,666294]],507444,634221⟩,⟨29,114688,(-16),(-16),[28,57],[],[[10600067,10141315,10600067,11058819,10993283,11058819,10600067,9385813,0],[0,4782170,4323418,3864666,3930202,3864666,4323418,4782170,4323418]],[[250451,10424261,10883013,11341765,11276229,11341765,10883013,9668760,0],[250451,5081240,4622488,4163736,4229272,4163736,4622488,5081240,0]],[[0],[10600067,10141315,10600067,11058819,10993283,11058819,10600067,9385813,0],[10600067,15382237,14923485,15382237,15840989,15775453,15840989,15382237,14923485,15382237,15840989,15775453,15840989,15382237,14923485,13709231,4323418]],[[0],[250451,10424261,10883013,11341765,11276229,11341765,10883013,9668760,0],[500902,10674712,15505501,15964253,16423005,16357469,16423005,15964253,15505501,15964253,16423005,16357469,16423005,15964253,14750000,9668760,0]],14923485,15505501⟩,⟨30,32768,0,(-2),[],[59,29],[],[],[[0]],[[0]],0,(-131072)⟩,⟨31,122880,(-16),(-16),[30,61],[],[[9813635,9322115,9813635,10305155,10174083,10305155,9813635,8927061,0],[0,4323418,3831898,3340378,3471450,3340378,3831898,4323418,3831898]],[[250451,9605061,10096581,10588101,10457029,10588101,10096581,9605061,0],[250451,4622488,4130968,3639448,3770520,3639448,4130968,4622488,0]],[[0],[9813635,9322115,9813635,10305155,10174083,10305155,9813635,8927061,0],[9813635,14137053,13645533,14137053,14628573,14497501,14628573,14137053,13645533,14137053,14628573,14497501,14628573,14137053,13645533,12758959,3831898]],[[0],[250451,9605061,10096581,10588101,10457029,10588101,10096581,9605061,0],[500902,9855512,14227549,14719069,15210589,15079517,15210589,14719069,14227549,14719069,15210589,15079517,15210589,14719069,14227549,9605061,0]],13645533,14227549⟩,⟨32,65536,(-16),(-16),[31,63],[],[[550802,288658,413297,396910,262144,0,179474,365175,550802],[0,185627,371328,550802,288658,153892,137505,262144,0]],[[438748,176604,117730,0,179004,14512,121178,285680,280459],[158289,153068,317570,424236,259744,438748,321018,262144,0]],[[0],[550802,288658,413297,396910,262144,0,179474,365175,550802],[550802,736429,922130,1101604,839460,964099,947712,812946,550802,736503,922130,1101604,839460,704694,688307,812946,550802]],[[0],[438748,176604,117730,0,179004,14512,121178,285680,280459],[597037,591816,756318,862984,698492,877496,759766,700892,438748,617752,709916,704695,724428,719207,601477,542603,280459]],550802,438748⟩,⟨33,81920,(-16),(-16),[32,65],[],[[0,327680,655360,1638400,1966080,1638400,655360,327680,0],[1966080,1638400,655360,327680,0,327680,655360,1638400,1966080]],[[55056,382736,710416,1693456,1966080,1638400,655360,327680,0],[1966080,1638400,655360,327680,0,272624,600304,1583344,1911024]],[[0],[0,327680,655360,1638400,1966080,1638400,655360,327680,0],[1966080,2293760,2621440,3604480,3932160,3604480,3276800,2293760,1966080,2293760,3276800,3604480,3932160,3604480,2621440,2293760,1966080]],[[0],[55056,382736,710416,1693456,1966080,1638400,655360,327680,0],[2021136,2348816,2676496,3659536,3932160,3604480,3276800,2293760,1966080,2293760,3276800,3604480,3877104,3549424,2566384,2238704,1911024]],1966080,1966080⟩,⟨34,65536,(-16),(-16),[33,67],[],[[16124,278268,540412,328225,147575,262144,474331,262144,0],[719604,457460,0,457460,572029,391379,0,441336,703480]],[[59145,321289,524288,262144,357425,262144,524288,262144,0],[524288,262144,0,262144,166863,262144,0,202999,465143]],[[0],[16124,278268,540412,328225,147575,262144,474331,262144,0],[735728,997872,1260016,1047829,867179,997872,1193935,981748,719604,981748,1243892,1031705,851055,965624,1177811,965624,703480]],[[0],[59145,321289,524288,262144,357425,262144,524288,262144,0],[583433,845577,1048576,786432,881713,786432,1048576,786432,524288,786432,989431,786432,822568,727287,989431,727287,465143]],719604,524288⟩,⟨35,98304,(-16),(-16),[34,69],[],[[0,393216,189694,1187225,1006883,1077415,176292,393216,0],[1187225,794009,503026,109810,180342,0,393216,794009,1187225]],[[66081,459297,852513,1253306,1121583,1253306,786432,393216,0],[1253306,860090,393216,0,131723,0,393216,794009,1187225]],[[0],[0,393216,189694,1187225,1006883,1077415,176292,393216,0],[1187225,1580441,1376919,2374450,2194108,2264640,1871424,1580441,1187225,1580441,1981234,2374450,2194108,2264640,1363517,1580441,1187225]],[[0],[66081,459297,852513,1253306,1121583,1253306,786432,393216,0],[1319387,1712603,2105819,2506612,2374889,2506612,2113396,1646522,1253306,1646522,2047315,2440531,2308808,2440531,1973657,1580441,1187225]],1187225,1253306⟩,⟨37,147456,(-16),(-16),[36,73],[],[[8140630,7550806,8140630,8337238,8402774,8337238,8140630,7550806,0],[0,2947162,2357338,2160730,2095194,2160730,2357338,2947162,2357338]],[[250451,7833752,8423576,8620184,8685720,8620184,8423576,7833752,0],[250451,3246232,2656408,2459800,2394264,2459800,2656408,3246232,0]],[[0],[8140630,7550806,8140630,8337238,8402774,8337238,8140630,7550806,0],[8140630,11087792,10497968,11087792,11284400,11349936,11284400,11087792,10497968,11087792,11284400,11349936,11284400,11087792,10497968,9908144,2357338]],[[0],[250451,7833752,8423576,8620184,8685720,8620184,8423576,7833752,0],[500902,8084203,11079984,11669808,11866416,11931952,11866416,11669808,11079984,11669808,11866416,11931952,11866416,11669808,11079984,7833752,0]],10497968,11079984⟩,⟨38,73728,(-16),(-16),[37,75],[],[[16123,294912,589824,462029,401489,294912,589824,294912,0],[589824,294912,0,294912,188335,127795,0,294912,573701]],[[163189,354057,597174,302262,597174,302262,589824,294912,0],[597174,302262,7350,294912,0,294912,0,243117,433985]],[[0],[16123,294912,589824,462029,401489,294912,589824,294912,0],[605947,884736,1179648,1051853,991313,884736,1179648,884736,589824,884736,1163525,1035730,975190,884736,1163525,868613,573701]],[[0],[163189,354057,597174,302262,597174,302262,589824,294912,0],[760363,951231,1194348,899436,1194348,899436,1186998,892086,597174,892086,1031159,884736,1031159,832941,1023809,728897,433985]],589824,597174⟩,⟨39,98304,(-16),(-16),[38,77],[],[[0,393216,786432,1966080,2359296,1966080,786432,393216,0],[2359296,1966080,786432,393216,0,393216,786432,1966080,2359296]],[[55056,448272,841488,2021136,2359296,1966080,786432,393216,0],[2359296,1966080,786432,393216,0,338160,731376,1911024,2304240]],[[0],[0,393216,786432,1966080,2359296,1966080,786432,393216,0],[2359296,2752512,3145728,4325376,4718592,4325376,3932160,2752512,2359296,2752512,3932160,4325376,4718592,4325376,3145728,2752512,2359296]],[[0],[55056,448272,841488,2021136,2359296,1966080,786432,393216,0],[2414352,2807568,3200784,4380432,4718592,4325376,3932160,2752512,2359296,2752512,3932160,4325376,4663536,4270320,3090672,2697456,2304240]],2359296,2359296⟩]
set_option maxRecDepth 200000 in
private def h3_f2_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[],[(14,0)],[(4,1),(15,0)],[(16,0)],[],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[],[(24,0)],[(1,2),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[],[(29,0)],[(12,1),(30,0)],[(6,2),(31,0)],[],[],[(0,3),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,3),(8,1)],[(16,1)],[],[],[],[(3,1),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,4),(2,4),(11,1),(20,1)],[(4,4)],[(1,3),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,5),(14,2)],[(1,4),(9,2),(25,1)],[(6,4)],[(0,5),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,2),(7,4),(28,1)],[],[],[],[(29,1)],[(8,2),(18,2)],[(12,3),(30,1)],[(4,6)],[(0,6),(6,5),(19,2),(31,1)],[],[],[(2,6),(20,2)]]
set_option maxRecDepth 200000 in
private def h3_f2_domL : List (List Nat) := [[22,30,31,32,38,39,40,41,42,48,49,50,58],[21,22,23,29,33,38,42,47,51,57,58,59],[21,22,23,29,33,38,42,47,51,57,58,59],[13,20,21,23,24,29,33,37,43,47,51,56,57,59,60,67],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[4,11,12,13,14,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,76],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,43,44,46,52,55,61,65,66,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,13,20,21,22,23,24,28,29,33,34,36,37,38,42,43,44,46,47,51,52,56,57,58,59,60,67,76],[62],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,46,52,55,61,65,66,68,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[18],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[20,21,22,23,24,29,33,36,38,42,43,44,47,51,56,57,58,59,60,67,76],[79],[13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[3,4,5,10,11,15,16,19,25,27,35,36,44,45,53,55,61,64,65,69,70,75,76,77],[3,4,5,11,12,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,68,69,75,76,77],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,75,76,77],[72],[13,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[2,3,4,5,6,10,16,19,25,26,27,35,36,44,45,53,54,55,61,64,70,74,75,76,77,78],[71],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,19,25,26,27,35,36,44,45,53,54,55,61,64,65,69,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[80],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[4,11,12,13,14,15,20,24,28,34,36,37,43,44,46,52,56,60,65,66,67,68,69,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[4,11,12,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,43,44,46,52,55,61,65,66,68,69,75,76,77],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,19,25,26,27,35,36,44,45,53,54,55,61,64,65,69,70,74,75,76,77],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[3,4,11,12,14,15,19,25,27,28,34,35,36,43,44,46,52,55,61,65,66,68,69,75,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[9],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77]]
private def h3_f2_domMs : List Nat := [290209229724188672,1011203535898935296,1011203535898935296,149521909108689608704,2236182634561536000,76114837499610796685328,2236182634561536000,76705133309969502369808,76075602139657110843408,265451002726551560706104,75707673887732998873104,586772509315104730317948,75707673887732998873104,265450993692964026898488,265082063271091549800504,265082063271091549800504,75707673887732998873104,586772509315104730317948,75707678461718818725904,4611686018427387904,265082063271091549800504,265450993684167933876280,75707673887732998873104,262144,76705133309969502369808,265451002726551560706104,265082063271091549800504,586772509315104730317948,75707673887595559911424,604462909807314587353088,75707673887732998873088,586772509315104730317948,266281101635882670722104,265450993693066971895864,265651588479968855786620,4722366482869645213696,75707385652683918548992,265451002726551560706104,586774851186910997054588,2361183241434822606848,290209229724188672,595027427288089754730750,290209229724188672,587402040485417121844348,586772509315104730317948,76075602139657110843408,290209229724188672,1208925819614629174706176,2236182634561536000,586772509315104730317948,76702791438163235633168,586772509315104730317948,290209229724188672,595027427288089754730750,76703908330870839769104,595027427288089754730750,76705133309969502369808,517738413742787424272,290209229724188672,1,290209229724188672,517738413742787424272,586772509315104730317948,586772509315104730317948,265450993692964026898488,595027427288089754730750,290209229724188672,285170585581759828167804,76705133309969502369808,595027427288089754730750,290209229724188672,256,290209229724188672,517738413742787424272,586772509315104730317948,586772509315104730317948,114335266241135380060184,595027427288089754730750,290209229724188672,512,265082063271091549800504]
private def h3_f2_rows2 : List Int := [-1504,-864,-632,0,-432,291,-392,339,-813,1650,-4405,3623,-4189,1658,3146,3271,-5044,5555,-4191,23120,3010,1966,-2677,26320,1035,2408,3307,5896,-3317,35300,-3061,5366,3355,1622,4421,46976,-2293,2327,3839,36100,-1504,9123,-1504,4220,6629,-117,-1504,47232,-392,5579,147,5019,-1504,8850,1568,6590,915,-757,-1504,57472,-1504,-501,6455,5293,1689,9624,-1504,4131,779,10813,-1504,55168,-1504,267,7052,4970,1643,10445,-1504,40100,3370]
private def h3_f2_cols2 : List Int := [0,22586,16205,12917,11880,12925,16260,22783,0,0,13989,9131,6600,5844,6600,9131,14115,22799,0,9131,5152,3332,2800,3332,5152,9135,16267,12917,6600,3332,2152,1828,2152,3332,6600,12994,11945,5844,2800,1828,1504,1828,2800,5844,12085,12917,6600,3332,2152,1828,2152,3332,6600,13106,16299,9131,5152,3332,2800,3332,5152,9188,0,22721,14111,9131,6600,5844,6600,9170,14150,0,0,22705,16293,12948,11960,12945,16348,0,0]
set_option maxRecDepth 200000 in
private def h3_f2_bands2 : List BandAny := [.b0 20 8 (-4) 0 [19,39,59,79],.b0 24 8 (-4) 8 [23,47,71],.b0 30 8 0 (-2) [29,59],.b0 36 12 0 0 [35,71],.b0 40 16 0 0 [39,79],.b1 6 2 (-52) (-58) [5,11,17,41,53,65,77] [59,71,35,29,47,23] [[80,536,465,536,488,536,465,536,0],[0,93,220,425,354,441,255,441,424],[99,82,99,0,99,98,115,114,131],[66,58,0,58,66,65,15,81,98],[336,344,237,328,0,328,153,360,368],[24,16,8,0,8,16,24,48,56],[40,32,8,0,8,32,40,64,72]] [[140,613,524,613,613,613,524,613,0],[0,192,221,562,634,821,678,834,834],[11,11,11,0,3,3,3,3,3],[8,16,8,8,8,8,8,8,0],[16,16,8,0,0,0,0,8,8],[32,32,8,0,0,8,16,24,24],[40,40,16,8,8,0,8,32,32]] [[0],[80,536,465,536,488,536,465,536,0],[80,536,629,756,961,890,977,913,977,960,977,960,977,960,977,960,424],[179,635,728,855,1060,1043,1076,1059,1076,1059,1076,1075,1092,1091,1108,1091,1108,1091,1108,1091,1108,1091,1108,1091,555],[245,701,794,921,1126,1118,1142,1134,1142,1134,1142,1141,1158,1157,1174,1166,1174,1166,1174,1173,1190,1189,1206,1189,1206,1189,1206,1189,1206,1189,1206,1189,653],[581,1037,1130,1257,1462,1470,1478,1486,1478,1486,1478,1486,1494,1502,1510,1518,1510,1518,1510,1518,1526,1534,1542,1550,1542,1550,1542,1550,1558,1566,1574,1566,1574,1566,1574,1566,1574,1566,1574,1557,1021],[605,1061,1154,1281,1486,1494,1502,1510,1502,1510,1502,1510,1518,1526,1534,1542,1534,1542,1534,1542,1550,1558,1566,1574,1566,1574,1566,1574,1582,1590,1598,1606,1598,1606,1598,1606,1614,1622,1630,1622,1630,1622,1630,1622,1630,1622,1630,1613,1077],[645,1101,1194,1321,1526,1534,1542,1550,1542,1550,1542,1550,1558,1566,1574,1582,1574,1582,1574,1582,1590,1598,1606,1614,1606,1614,1606,1614,1622,1630,1638,1646,1638,1646,1638,1646,1654,1662,1670,1678,1670,1678,1670,1678,1686,1694,1702,1694,1702,1694,1702,1694,1702,1694,1702,1685,1149]] [[0],[140,613,524,613,613,613,524,613,0],[140,613,805,834,1175,1247,1434,1345,1447,1447,1447,1447,1447,1447,1447,1447,834],[151,624,816,845,1186,1258,1445,1445,1458,1458,1458,1458,1458,1458,1458,1458,1458,1458,1450,1450,1450,1450,1450,1450,837],[159,632,824,853,1194,1266,1453,1461,1466,1474,1474,1474,1474,1474,1474,1474,1474,1474,1474,1466,1466,1466,1466,1466,1466,1458,1458,1458,1458,1458,1458,1450,837],[175,648,840,869,1210,1282,1469,1477,1482,1490,1490,1490,1490,1490,1490,1490,1490,1490,1490,1490,1482,1482,1482,1482,1482,1482,1482,1474,1474,1474,1474,1474,1474,1466,1466,1466,1466,1466,1466,1458,845],[207,680,872,901,1242,1314,1501,1509,1514,1522,1522,1522,1522,1522,1522,1522,1522,1522,1522,1522,1522,1514,1514,1514,1514,1514,1514,1514,1506,1506,1506,1506,1506,1506,1506,1498,1498,1498,1498,1498,1498,1490,1490,1490,1490,1490,1490,1482,869],[247,720,912,941,1282,1354,1541,1549,1554,1562,1562,1562,1562,1562,1562,1562,1562,1562,1562,1562,1562,1562,1554,1554,1554,1554,1554,1554,1554,1546,1546,1546,1546,1546,1546,1546,1538,1538,1538,1538,1538,1538,1538,1530,1530,1530,1530,1530,1530,1522,1522,1522,1522,1522,1522,1514,901]] 1606 1546,.b1 7 6 (-88) (-88) [6,13,20,27,34,41,48,55,62,69,76] [] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0,.b1 8 4 (-44) (-32) [7,15,31,55,63] [71,79,39,47,23] [[80,488,447,488,440,488,447,488,0],[16,0,16,0,16,0,16,0,16],[22,38,9,38,22,38,0,38,22],[496,320,496,480,496,0,496,470,496],[0,16,0,16,0,16,0,16,0]] [[140,613,494,613,565,613,494,613,0],[13,0,13,0,13,0,13,0,13],[0,13,0,13,0,13,0,13,0],[487,456,487,0,487,10,487,474,487],[3,16,3,16,0,16,3,16,3]] [[0],[80,488,447,488,440,488,447,488,0],[96,504,488,504,488,504,488,504,488,504,488,504,488,504,488,504,16],[118,526,542,526,542,526,542,526,542,526,542,526,542,526,542,526,542,526,542,526,542,526,542,526,38],[614,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,1038,1022,534],[614,1022,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1054,1038,1022,534]] [[0],[140,613,494,613,565,613,494,613,0],[153,626,613,626,613,626,613,626,613,626,613,626,613,626,613,626,13],[153,626,639,626,639,626,639,626,639,626,639,626,639,626,639,626,639,626,639,626,639,626,639,626,13],[640,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,1126,1113,500],[643,1116,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1142,1129,1116,503]] 1038 1129,.b1 9 6 (-56) (-56) [8,17,26,44,53,62,80] [71,35] [[80,824,793,824,824,824,793,824,0],[31,0,31,31,31,31,31,31,31],[31,0,31,31,31,31,31,31,31],[29,29,29,29,29,29,0,29,29],[24,24,0,24,24,24,24,24,24],[61,61,61,61,61,61,0,37,61],[24,24,24,24,24,24,0,0,24]] [[140,949,916,949,949,949,916,949,0],[83,50,83,66,0,66,83,66,83],[81,16,0,81,81,81,30,63,81],[9,9,9,9,9,0,9,9,9],[24,24,0,24,24,24,24,24,24],[17,0,24,17,17,24,24,0,24],[24,0,18,24,24,24,24,0,24]] [[0],[80,824,793,824,824,824,793,824,0],[111,855,824,855,855,855,855,855,855,855,855,855,855,855,855,855,31],[142,886,855,886,886,886,886,886,886,886,886,886,886,886,886,886,886,886,886,886,886,886,886,886,62],[171,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,91],[195,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,939,115],[256,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,176],[280,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,200]] [[0],[140,949,916,949,949,949,916,949,0],[223,1032,999,1032,1032,1032,1032,1032,1015,1032,1032,1032,1032,1032,1015,1032,83],[304,1113,1080,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1113,1096,1113,164],[313,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,1122,173],[337,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,1146,197],[354,1163,1163,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,1170,221],[378,1187,1187,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,1194,245]] 1024 1194,.b1 11 10 (-56) (-56) [10,21,32,43,54,65,76] [] [[80,1888,1984,1984,1984,1984,1984,1888,0],[0,34,34,34,34,34,34,34,19],[5,39,39,39,0,39,39,39,24],[146,146,0,146,83,146,146,146,146],[80,245,245,200,107,200,245,245,0],[40,40,40,0,0,0,40,40,40],[80,200,200,131,160,131,200,200,0]] [[140,2013,2109,2109,2109,2109,2109,2013,0],[17,96,96,96,96,96,96,96,0],[70,96,96,96,73,96,96,96,0],[19,19,19,19,0,19,19,19,19],[140,236,236,187,232,187,236,232,0],[25,25,25,0,0,21,25,25,25],[140,310,310,237,285,237,310,306,0]] [[0],[80,1888,1984,1984,1984,1984,1984,1888,0],[80,1888,1984,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2018,2003,1907,19],[85,1893,1989,2023,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2057,2042,2027,1931,43],[231,2039,2135,2169,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2203,2188,2173,2077,189],[311,2119,2284,2380,2414,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2448,2433,2418,2322,2077,189],[351,2159,2324,2420,2454,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2488,2473,2458,2362,2117,229],[431,2239,2404,2524,2620,2654,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2688,2673,2658,2562,2362,2117,229]] [[0],[140,2013,2109,2109,2109,2109,2109,2013,0],[157,2030,2126,2205,2205,2205,2205,2205,2205,2205,2205,2205,2205,2205,2109,2013,0],[227,2100,2196,2275,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2301,2205,2109,2013,0],[246,2119,2215,2294,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2320,2224,2128,2032,19],[386,2259,2355,2451,2530,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2556,2552,2456,2360,2264,2032,19],[411,2284,2380,2476,2555,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2581,2577,2481,2385,2289,2057,44],[551,2424,2594,2690,2786,2865,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2891,2887,2883,2787,2691,2595,2363,2057,44]] 2688 2891,.b1 12 4 (-12) (-16) [11] [59,71,35,47,23] [[576,400,256,144,64,16,0,16,64]] [[1024,784,576,400,256,144,64,16,0]] [[0],[576,400,256,144,64,16,0,16,64]] [[0],[1024,784,576,400,256,144,64,16,0]] 0 0,.b1 13 12 (-48) (-48) [12,25,38,51,64,77] [] [[80,1832,1896,1880,1896,1880,1896,1832,0],[0,43,43,43,43,43,43,43,43],[90,133,35,133,133,34,0,133,133],[112,112,32,112,112,112,0,112,112],[80,177,177,108,114,108,177,177,0],[96,96,48,0,48,48,48,96,92]] [[140,1957,2037,2021,2021,2023,2037,1957,0],[8,16,16,0,14,2,16,16,16],[128,142,0,126,47,128,80,142,128],[0,0,0,0,0,0,0,0,0],[140,288,288,215,240,215,288,284,0],[48,48,3,3,3,0,0,48,48]] [[0],[80,1832,1896,1880,1896,1880,1896,1832,0],[80,1832,1896,1939,1939,1939,1939,1939,1939,1939,1939,1939,1939,1939,1939,1875,43],[170,1922,1986,2029,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2072,2008,176],[282,2034,2098,2141,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2184,2120,288],[362,2114,2211,2275,2318,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2361,2297,2120,288],[458,2210,2307,2371,2414,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2457,2453,2389,2212,380]] [[0],[140,1957,2037,2021,2021,2023,2037,1957,0],[148,1965,2045,2053,2053,2037,2051,2053,2053,2053,2053,2039,2053,2053,2053,1973,16],[276,2093,2173,2187,2195,2195,2179,2193,2195,2195,2195,2195,2181,2195,2195,2195,2195,2195,2181,2195,2195,2195,2181,2101,144],[276,2093,2173,2187,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2195,2181,2101,144],[416,2233,2381,2461,2475,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2483,2479,2465,2385,2101,144],[464,2281,2429,2509,2523,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2531,2527,2513,2433,2149,192]] 2457 2531,.b1 14 6 (-40) (-40) [13,27,41,55,69] [] [[80,204,195,139,145,136,143,165,0],[90,48,40,31,0,6,28,4,26],[86,60,36,27,18,3,24,0,23],[982,956,932,401,0,898,920,896,918],[109,83,59,50,50,24,0,24,45]] [[140,353,330,257,270,257,291,296,0],[133,90,73,37,13,18,28,0,3],[102,120,77,55,24,0,5,15,20],[878,840,818,782,0,763,773,634,747],[124,129,98,69,38,14,0,24,34]] [[0],[80,204,195,139,145,136,143,165,0],[170,294,285,244,235,226,233,255,223,230,221,165,171,193,169,191,26],[256,380,371,345,321,312,319,341,315,317,308,281,258,279,256,278,251,253,244,217,194,216,192,214,49],[1238,1362,1353,1327,1303,1294,1301,1323,1297,1299,1290,1264,1240,1261,1238,1260,1234,1235,1226,1200,1176,1198,1174,1196,1170,1171,1162,1136,1112,1134,1110,1132,967],[1347,1471,1462,1436,1412,1412,1410,1432,1406,1408,1399,1373,1349,1370,1347,1369,1343,1344,1335,1310,1285,1307,1284,1305,1279,1280,1271,1246,1222,1243,1220,1241,1215,1216,1207,1182,1158,1179,1156,1177,1012]] [[0],[140,353,330,257,270,257,291,296,0],[273,486,463,426,403,390,424,429,386,369,333,309,319,324,296,299,3],[375,588,606,583,546,523,526,544,549,506,489,453,429,439,444,449,419,389,354,334,339,344,316,319,23],[1253,1466,1484,1461,1424,1401,1404,1422,1427,1389,1367,1331,1307,1317,1322,1327,1297,1267,1237,1212,1217,1222,1194,1197,1166,1137,1112,1117,1089,1092,1063,1066,770],[1377,1590,1608,1613,1590,1559,1530,1546,1551,1556,1525,1496,1465,1441,1446,1456,1461,1426,1401,1366,1341,1351,1356,1361,1331,1301,1271,1246,1251,1256,1228,1231,1200,1171,1146,1151,1123,1126,1097,1100,804]] 1286 1342,.b1 17 16 (-32) (-32) [16,33,50,67] [] [[80,2056,2239,2244,2239,2244,2239,2056,0],[11,69,74,69,64,69,46,69,0],[80,544,405,544,504,544,405,544,0],[69,64,0,64,0,64,0,64,59]] [[140,2181,2368,2373,2364,2373,2368,2181,0],[0,186,195,186,185,190,185,190,3],[140,669,664,669,629,669,664,669,0],[10,5,0,5,0,0,0,5,0]] [[0],[80,2056,2239,2244,2239,2244,2239,2056,0],[91,2067,2250,2308,2313,2318,2313,2318,2313,2308,2313,2308,2313,2308,2239,2056,0],[171,2147,2611,2794,2852,2857,2862,2857,2862,2857,2862,2857,2862,2857,2862,2857,2852,2857,2852,2857,2852,2783,2600,2056,0],[240,2216,2680,2863,2921,2926,2931,2926,2931,2926,2931,2926,2931,2926,2931,2926,2921,2926,2921,2926,2921,2926,2921,2916,2921,2916,2921,2916,2911,2842,2659,2115,59]] [[0],[140,2181,2368,2373,2364,2373,2368,2181,0],[140,2181,2368,2554,2563,2568,2559,2568,2563,2558,2563,2558,2563,2558,2371,2184,3],[280,2321,2850,3037,3223,3232,3237,3232,3237,3232,3237,3232,3237,3232,3237,3232,3227,3232,3227,3232,3227,3040,2853,2184,3],[290,2331,2860,3047,3233,3242,3247,3242,3247,3242,3247,3242,3247,3242,3247,3242,3237,3242,3237,3242,3237,3242,3237,3232,3237,3232,3237,3232,3227,3040,2853,2184,3]] 2921 3237,.b1 19 18 (-32) (-32) [18,37,56,75] [] [[80,1832,1912,1896,1898,1896,1912,1832,0],[73,57,59,0,59,57,59,69,59],[80,320,273,320,248,320,273,320,0],[76,86,14,72,76,72,0,72,88]] [[140,1957,2023,2007,2023,2007,2023,1957,0],[0,66,82,66,82,62,82,75,82],[140,445,398,445,373,445,398,445,0],[61,70,16,67,77,70,0,70,86]] [[0],[80,1832,1912,1896,1898,1896,1912,1832,0],[153,1905,1985,1969,1971,1969,1985,1969,1971,1981,1971,1969,1971,1981,1971,1891,59],[233,1985,2225,2305,2289,2305,2289,2305,2289,2305,2301,2305,2301,2305,2301,2291,2301,2291,2301,2291,2301,2291,2211,1891,59],[309,2061,2301,2381,2391,2381,2391,2381,2391,2381,2391,2393,2391,2393,2391,2393,2377,2393,2389,2393,2389,2393,2389,2379,2389,2379,2389,2379,2389,2379,2299,1979,147]] [[0],[140,1957,2023,2007,2023,2007,2023,1957,0],[140,1957,2023,2089,2105,2089,2105,2089,2105,2098,2105,2098,2105,2098,2105,2039,82],[280,2097,2402,2468,2534,2550,2534,2550,2534,2550,2543,2550,2543,2550,2543,2550,2543,2550,2543,2550,2543,2550,2484,2039,82],[341,2158,2463,2529,2595,2611,2620,2611,2620,2627,2620,2627,2620,2636,2620,2636,2620,2636,2629,2636,2629,2636,2629,2636,2629,2636,2629,2636,2629,2636,2570,2125,168]] 2377 2620,.b2 18 6 0 0 377 17 53 [71,35] [(2,337),(3,313),(4,289),(5,294),(6,290),(10,402),(16,268),(26,283),(27,377),(35,307),(36,132),(44,0),(45,278),(53,97),(54,227),(64,217),(70,170),(74,217),(75,242),(76,177),(77,242),(78,170)] [(1,231),(2,159),(3,135),(4,159),(5,135),(6,159),(7,184),(17,174),(26,123),(27,166),(35,96),(36,94),(44,24),(45,70),(53,0),(54,94),(63,118),(73,111),(74,87),(75,83),(76,88),(77,64),(78,23)],.b2 28 12 0 0 287 27 55 [] [(2,216),(3,168),(4,105),(5,179),(6,206),(10,209),(16,173),(26,275),(27,131),(35,184),(36,10),(44,0),(45,156),(53,97),(54,124),(64,132),(70,182),(74,192),(75,223),(76,89),(77,223),(78,182)] [(1,152),(2,104),(3,63),(4,111),(5,63),(6,94),(7,142),(17,203),(26,162),(27,77),(35,130),(36,150),(44,178),(45,60),(53,0),(54,12),(63,60),(73,97),(74,80),(75,107),(76,95),(77,118),(78,70)],.b2 29 28 0 0 3882 28 57 [] [(20,2549),(21,2725),(22,2709),(23,2725),(24,2549),(29,2725),(33,2725),(36,140),(38,2709),(42,2709),(43,2405),(44,0),(47,2725),(51,2725),(56,2549),(57,2725),(58,2709),(59,2725),(60,2549),(67,2405),(76,125)] [(4,205),(12,1237),(13,1285),(14,1237),(20,1269),(24,1269),(28,1237),(34,1237),(36,140),(37,1285),(43,1285),(44,0),(46,1237),(52,1237),(56,1269),(60,1269),(66,1237),(67,1285),(68,1237)],.b2 31 30 0 0 3570 30 61 [] [(13,2293),(20,2421),(21,2549),(22,2517),(23,2549),(24,2421),(29,2549),(33,2549),(36,140),(37,2293),(38,2517),(42,2517),(43,2293),(44,0),(47,2549),(51,2549),(56,2421),(57,2549),(58,2517),(59,2549),(60,2421),(67,2293),(76,125)] [(4,205),(12,1141),(13,1173),(14,1141),(20,1141),(24,1141),(28,1141),(34,1141),(36,140),(37,1173),(43,1173),(44,0),(46,1141),(52,1141),(56,1141),(60,1141),(66,1141),(67,1173),(68,1141)],.b2 32 16 0 0 91 31 63 [] [(2,78),(3,34),(4,32),(5,50),(6,75),(10,70),(16,64),(26,91),(27,58),(35,27),(36,0),(44,0),(45,57),(53,17),(54,6),(64,14),(70,15),(74,9),(75,34),(76,0),(77,50),(78,7)] [(2,84),(3,40),(4,91),(5,57),(6,81),(10,76),(16,76),(26,84),(27,74),(35,33),(36,91),(44,91),(45,64),(53,32),(54,0),(64,27),(70,21),(74,16),(75,40),(76,59),(77,57),(78,13)],.b2 33 20 0 0 368 32 65 [] [(3,288),(4,368),(5,279),(10,161),(11,119),(15,119),(16,35),(19,119),(25,115),(27,279),(35,272),(36,310),(44,240),(45,279),(53,160),(55,119),(61,63),(64,39),(65,119),(69,80),(70,0),(75,237),(76,269),(77,240)] [(1,448),(2,208),(3,128),(4,99),(5,131),(6,211),(7,409),(17,409),(26,169),(27,208),(35,89),(36,128),(44,58),(45,96),(53,89),(54,176),(63,413),(73,409),(74,169),(75,80),(76,0),(77,80),(78,160)],.b2 34 16 0 0 491 33 67 [] [(3,22),(4,192),(5,9),(11,268),(12,204),(14,200),(15,278),(19,272),(25,264),(28,204),(34,200),(36,258),(37,97),(43,93),(44,129),(46,204),(52,200),(55,299),(61,239),(65,268),(66,204),(68,200),(69,239),(75,1),(76,122),(77,0)] [(2,156),(3,355),(4,369),(5,351),(6,101),(10,316),(11,39),(15,39),(16,190),(19,98),(25,94),(26,163),(27,355),(35,288),(36,362),(44,233),(45,355),(53,176),(54,121),(55,98),(61,41),(64,194),(65,39),(69,0),(70,155),(74,78),(75,334),(76,299),(77,342)],.b2 35 24 0 0 275 34 69 [] [(2,94),(3,274),(4,275),(5,266),(6,39),(10,238),(16,112),(26,32),(27,274),(35,197),(36,210),(44,70),(45,274),(53,85),(54,0),(64,116),(70,77),(75,243),(76,195),(77,246)] [(1,294),(2,125),(3,29),(4,80),(5,32),(6,128),(7,255),(17,255),(26,96),(27,190),(35,0),(36,174),(44,65),(45,78),(53,0),(54,174),(63,259),(73,259),(74,105),(75,9),(76,0),(77,0),(78,96)],.b2 37 36 0 0 2794 36 73 [] [(13,1957),(20,2037),(21,2021),(23,2021),(24,2037),(29,2021),(33,2021),(36,140),(37,1957),(43,1957),(44,0),(47,2021),(51,2021),(56,2037),(57,2021),(59,2021),(60,2037),(67,1957),(76,125)] [(4,205),(12,853),(13,837),(14,853),(20,757),(24,757),(28,853),(34,853),(36,140),(37,837),(43,837),(44,0),(46,853),(52,853),(56,757),(60,757),(66,853),(67,837),(68,853)],.b2 38 18 0 0 442 37 75 [] [(3,189),(4,294),(5,185),(11,311),(12,110),(14,114),(15,311),(19,325),(25,313),(27,328),(28,167),(34,158),(35,169),(36,325),(44,103),(45,271),(46,110),(52,101),(53,0),(55,325),(61,260),(65,299),(66,98),(68,102),(69,260),(75,172),(76,228),(77,179)] [(2,254),(3,263),(4,214),(5,251),(6,215),(10,254),(16,128),(26,189),(27,273),(35,171),(36,164),(44,0),(45,273),(53,59),(54,201),(64,146),(70,107),(74,154),(75,220),(76,122),(77,220),(78,115)],.b2 39 24 0 0 464 38 77 [] [(2,272),(3,368),(4,464),(5,358),(6,131),(10,257),(16,131),(19,113),(25,109),(26,131),(27,324),(35,246),(36,275),(44,135),(45,423),(53,246),(54,135),(55,149),(61,92),(64,135),(70,96),(74,135),(75,294),(76,341),(77,295),(78,0)] [(1,464),(2,265),(3,169),(4,123),(5,170),(6,266),(7,425),(17,425),(26,137),(27,218),(35,41),(36,314),(44,137),(45,218),(53,140),(54,314),(63,429),(73,429),(74,202),(75,96),(76,0),(77,96),(78,192)],.b3 10 4 4 6 2832 9 49 69 [59,79,29,39,19] [(3,189),(4,358),(5,181),(11,503),(12,430),(14,443),(15,503),(19,503),(25,499),(27,189),(28,430),(34,430),(35,112),(36,293),(44,153),(45,189),(46,430),(52,430),(53,0),(55,503),(61,453),(65,503),(66,438),(68,430),(69,468),(75,173),(76,278),(77,173)] [(2,188),(3,204),(4,152),(5,210),(6,194),(10,188),(16,156),(26,152),(27,212),(35,186),(36,86),(44,0),(45,212),(53,154),(54,152),(64,175),(70,121),(74,171),(75,190),(76,126),(77,190),(78,171)] [(1,2171),(2,1531),(3,613),(4,185),(5,656),(6,1572),(7,2117),(17,2117),(26,1612),(27,456),(35,657),(36,0),(44,58),(45,594),(53,572),(54,1472),(63,2161),(73,2151),(74,1527),(75,665),(76,249),(77,731),(78,1579)] [[-1,-1,-1,-1,-1,377,546,562,399,568,552,375,-1,-1,-1,-1,-1],[-1,-1,-1,-1,691,707,655,713,697,707,655,713,697,-1,-1,-1,-1],[-1,-1,-1,691,707,655,713,697,-1,687,703,651,709,693,-1,-1,-1],[-1,-1,691,618,634,582,640,624,687,618,655,582,640,624,655,-1,-1],[-1,377,715,642,445,655,715,345,618,655,689,616,358,629,689,651,-1],[-1,715,589,618,634,582,640,711,341,689,634,582,640,624,503,685,264],[-1,642,715,691,707,655,715,697,618,641,657,605,663,647,657,616,305],[505,715,691,582,691,707,655,713,697,672,640,678,662,-1,609,653,339],[401,655,-1,691,626,361,618,678,484,659,594,367,586,624,-1,616,266],[505,715,678,-1,674,693,629,693,674,693,655,693,674,582,620,639,307],[445,642,715,674,693,642,693,674,605,670,689,625,689,670,654,584,-1],[341,715,589,601,620,556,620,665,152,657,620,556,620,601,468,607,-1],[-1,655,715,650,419,642,680,605,605,175,657,592,279,584,622,121,-1],[-1,-1,678,601,620,582,620,601,628,601,620,556,620,601,574,-1,-1],[-1,-1,-1,678,693,629,693,674,-1,624,643,579,643,624,-1,-1,-1],[-1,-1,-1,-1,674,693,629,693,674,658,620,658,639,-1,-1,-1,-1],[-1,-1,-1,-1,-1,344,449,468,363,468,449,344,-1,-1,-1,-1,-1]],.b3 15 8 0 (-2) 1078 14 44 74 [59,29] [(3,189),(4,270),(5,181),(11,151),(15,151),(19,151),(25,147),(27,189),(35,112),(36,205),(44,65),(45,190),(53,0),(55,151),(61,94),(65,151),(69,112),(75,158),(76,190),(77,161)] [(2,569),(3,341),(4,206),(5,342),(6,514),(10,441),(16,319),(26,507),(27,341),(35,263),(36,140),(44,0),(45,342),(53,151),(54,504),(64,319),(70,279),(74,481),(75,310),(76,126),(77,322),(78,426)] [(2,531),(3,230),(4,112),(5,218),(6,479),(10,364),(16,292),(26,479),(27,275),(35,207),(36,46),(44,0),(45,224),(53,104),(54,469),(64,295),(70,256),(74,461),(75,269),(76,125),(77,256),(78,391)] [[-1,-1,-1,-1,-1,758,839,750,531,703,784,695,-1,-1,-1,-1,-1],[-1,-1,-1,-1,720,711,622,493,720,492,508,589,665,-1,-1,-1,-1],[-1,-1,-1,720,492,357,493,665,-1,716,488,696,777,688,-1,-1,-1],[-1,-1,758,530,611,531,703,-1,588,-1,681,453,533,454,658,-1,-1],[-1,630,774,546,411,547,719,508,-1,658,634,406,271,407,579,654,-1],[-1,646,759,531,612,532,704,524,696,506,569,341,421,342,514,410,619],[-1,631,493,720,774,685,493,665,712,663,435,300,436,608,302,319,572],[546,493,655,-1,720,589,655,493,697,453,468,549,626,-1,413,298,507],[531,655,-1,592,-1,727,759,730,511,672,704,675,-1,431,-1,601,263],[693,492,470,-1,632,631,602,473,632,461,658,509,577,-1,619,357,216],[709,508,492,632,461,277,473,577,569,628,457,665,697,668,375,391,-1],[694,524,670,499,531,511,615,484,504,384,593,422,453,434,538,344,-1],[-1,655,686,515,331,527,631,598,-1,319,546,375,191,387,491,279,-1],[-1,-1,671,500,532,512,616,-1,430,-1,481,310,341,322,426,-1,-1],[-1,-1,-1,662,694,665,473,577,-1,575,404,220,416,520,-1,-1,-1],[-1,-1,-1,-1,632,509,480,473,593,422,437,469,538,-1,-1,-1,-1],[-1,-1,-1,-1,-1,639,671,642,480,584,616,587,-1,-1,-1,-1,-1]],.b3 16 8 2 0 529 15 31 63 [79,47] [(3,185),(4,245),(5,176),(11,118),(15,118),(19,115),(25,111),(27,188),(35,111),(36,180),(44,40),(45,189),(53,0),(55,117),(61,58),(65,118),(69,81),(75,154),(76,165),(77,156)] [(2,170),(3,214),(4,173),(5,188),(6,118),(10,182),(16,61),(26,107),(27,186),(35,139),(36,140),(44,0),(45,187),(53,37),(54,169),(64,115),(70,75),(74,150),(75,182),(76,125),(77,168),(78,98)] [(2,255),(3,299),(4,209),(5,273),(6,203),(10,267),(16,141),(26,193),(27,262),(35,225),(36,140),(44,0),(45,272),(53,114),(54,246),(64,194),(70,160),(74,236),(75,268),(76,161),(77,254),(78,184)] [[-1,-1,-1,-1,-1,355,415,459,390,433,363,294,-1,-1,-1,-1,-1],[-1,-1,-1,-1,367,427,358,306,288,332,291,306,237,-1,-1,-1,-1],[-1,-1,-1,300,329,288,303,300,-1,281,325,292,352,283,-1,-1,-1],[-1,-1,358,402,431,376,306,-1,293,-1,281,325,384,315,229,-1,-1],[-1,370,350,394,385,368,304,249,-1,293,257,254,245,228,257,218,-1],[-1,362,359,403,432,377,307,297,295,254,170,222,282,213,118,250,218],[-1,371,305,354,414,345,305,251,327,228,272,231,246,176,155,111,147],[366,302,299,-1,300,360,291,306,319,295,260,320,251,-1,119,148,179],[375,284,-1,300,-1,335,395,427,370,413,344,274,-1,193,-1,165,148],[367,303,230,-1,336,347,338,286,280,300,243,286,217,-1,188,197,77],[349,303,304,265,297,240,283,263,226,261,293,261,279,263,220,186,-1],[358,304,338,370,351,356,286,255,169,155,261,293,304,295,209,115,-1],[-1,304,330,362,305,348,278,264,-1,115,190,222,165,208,138,75,-1],[-1,-1,339,371,352,357,287,-1,192,-1,150,191,202,193,133,-1,-1],[-1,-1,-1,323,334,325,285,215,-1,208,240,183,226,156,-1,-1,-1],[-1,-1,-1,-1,269,300,271,286,231,263,229,249,231,-1,-1,-1,-1],[-1,-1,-1,-1,-1,304,315,347,338,333,263,254,-1,-1,-1,-1,-1]],.b3 21 12 0 0 1778 20 41 62 [] [(3,189),(4,278),(5,181),(11,183),(15,183),(19,183),(25,179),(27,189),(35,112),(36,213),(44,73),(45,190),(53,0),(55,183),(61,126),(65,183),(69,144),(75,169),(76,198),(77,161)] [(1,1305),(2,1077),(3,391),(4,126),(5,437),(6,1093),(7,1220),(17,1240),(26,1194),(27,411),(35,423),(36,61),(44,0),(45,437),(53,334),(54,1070),(63,1266),(73,1217),(74,1020),(75,391),(76,77),(77,448),(78,1037)] [(2,536),(3,339),(4,212),(5,324),(6,481),(10,448),(16,322),(26,474),(27,339),(35,255),(36,146),(44,0),(45,339),(53,143),(54,510),(64,350),(70,311),(74,448),(75,308),(76,132),(77,304),(78,393)] [[-1,-1,-1,-1,1494,1583,1486,1258,626,1282,1409,1498,1401,-1,-1,-1,-1],[-1,-1,-1,1488,1260,574,309,1488,1276,1403,309,1429,1518,1421,-1,-1,-1],[-1,-1,1488,1260,574,309,620,1276,1484,1256,1423,1383,1472,1375,1423,-1,-1],[-1,1494,1266,600,689,626,1282,1409,-1,1423,1377,612,701,604,1377,1419,-1],[-1,1518,1290,604,339,650,1306,1433,1429,1378,1150,464,278,510,1166,1373,1352],[-1,1495,1267,626,715,627,1283,1410,1453,1305,1077,523,612,515,1093,1220,1313],[-1,244,1488,1260,1348,1251,620,1276,1431,1203,517,252,563,1219,1346,179,1267],[624,620,1253,1488,1544,1447,1253,1449,1384,1423,270,581,1237,1364,-1,1366,1194],[626,1253,1449,-1,1474,1503,1466,1249,637,1377,1423,1418,1381,-1,1384,1320,446],[1259,1449,-1,1400,1203,574,260,1445,1220,606,1377,1409,1438,1401,1338,549,407],[1455,244,1400,1203,574,260,631,1220,1396,1199,606,1363,1392,1355,567,126,-1],[1479,1406,1209,580,609,637,1226,563,1339,1329,1132,592,621,584,1149,460,-1],[1456,1430,1233,604,290,661,1250,1196,1266,1290,1093,464,198,521,1110,-1,-1],[-1,1449,1253,606,635,638,1227,1392,-1,1217,1020,503,532,495,1037,-1,-1],[-1,-1,1449,1239,1268,1231,1410,1220,1343,1146,517,203,574,1163,-1,-1,-1],[-1,-1,-1,1435,1464,1427,260,1361,1220,535,221,592,1181,-1,-1,-1,-1],[-1,-1,-1,-1,1386,1415,1378,1181,617,1206,1235,1198,-1,-1,-1,-1,-1]],.b3 22 10 0 0 1806 21 43 65 [] [(3,51),(4,203),(5,42),(11,266),(12,145),(14,148),(15,266),(19,266),(25,262),(27,95),(28,145),(34,145),(35,35),(36,182),(44,60),(46,145),(52,145),(55,266),(61,209),(65,266),(66,151),(68,145),(69,227),(75,0),(76,104),(77,3)] [(2,290),(3,447),(4,458),(5,438),(6,235),(10,418),(11,56),(15,56),(16,292),(19,202),(25,198),(26,374),(27,447),(35,369),(36,437),(44,297),(45,447),(53,257),(54,196),(55,56),(61,0),(64,301),(65,56),(69,17),(70,257),(74,203),(75,415),(76,378),(77,418),(78,148)] [(1,1322),(2,1147),(3,456),(4,157),(5,416),(6,1081),(7,1172),(17,1164),(26,1124),(27,383),(35,433),(36,62),(44,0),(45,479),(53,305),(54,1061),(63,1198),(73,1210),(74,1066),(75,441),(76,145),(77,415),(78,1012)] [[-1,-1,-1,-1,-1,341,493,650,489,641,438,277,-1,-1,-1,-1,-1],[-1,-1,-1,-1,556,713,724,704,595,713,724,704,501,-1,-1,-1,-1],[-1,-1,-1,684,713,724,704,684,322,558,709,720,700,558,-1,-1,-1],[-1,-1,684,542,650,603,583,468,680,464,640,603,583,522,640,-1,-1],[-1,513,713,629,640,620,713,387,563,640,635,514,518,517,635,636,-1],[-1,713,703,582,650,603,703,709,469,635,592,603,583,445,563,631,409],[-1,703,713,592,713,724,713,699,563,563,656,667,647,444,523,559,434],[629,713,684,341,556,713,724,709,627,674,685,665,462,266,501,519,429],[542,592,468,684,569,290,563,645,581,640,460,238,437,523,407,583,292],[629,713,567,468,469,681,644,684,563,681,644,684,414,519,601,578,317],[378,703,713,598,681,644,684,646,446,563,677,640,680,514,596,506,-1],[-1,713,703,588,560,582,664,656,201,523,563,523,563,453,524,466,-1],[-1,462,713,598,560,600,674,405,446,201,523,475,438,478,484,-1,-1],[-1,-1,567,447,560,523,563,293,523,348,560,523,563,293,466,-1,-1],[-1,-1,-1,567,681,644,684,528,283,523,624,587,627,484,-1,-1,-1],[-1,-1,-1,-1,469,681,644,684,569,642,605,645,375,-1,-1,-1,-1],[-1,-1,-1,-1,-1,203,307,519,418,522,252,151,-1,-1,-1,-1,-1]],.b3 23 22 0 0 3887 22 45 68 [] [(4,205),(13,2125),(20,2229),(21,2285),(22,2229),(23,2285),(24,2229),(29,2285),(33,2285),(36,140),(37,2125),(38,2229),(42,2229),(43,2125),(44,0),(47,2285),(51,2285),(56,2229),(57,2285),(58,2229),(59,2285),(60,2229),(67,2125),(76,125)] [(4,205),(12,997),(13,1005),(14,997),(20,949),(24,949),(28,997),(34,997),(36,140),(37,1005),(43,1005),(44,0),(46,997),(52,997),(56,949),(60,949),(66,997),(67,1005),(68,997),(76,125)] [(4,205),(11,542),(12,661),(13,613),(14,661),(15,542),(19,542),(20,501),(24,501),(25,538),(28,661),(34,661),(36,140),(37,613),(43,613),(44,0),(46,661),(52,661),(55,542),(56,501),(60,501),(61,485),(65,542),(66,661),(67,613),(68,661),(69,503),(76,125)] [[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1202,2330,1202,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,2434,3122,2434,3122,2434,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,3226,3282,3290,3282,3290,3282,3226,-1,-1,-1,-1,-1],[-1,-1,-1,-1,345,3282,3290,3282,3178,3282,3290,3282,205,-1,-1,-1,-1],[-1,-1,-1,3226,3282,3226,3282,3226,3234,3226,3282,3226,3282,3226,-1,-1,-1],[-1,-1,2369,3282,3290,3282,3290,3282,3178,3282,3290,3282,3290,3282,2229,-1,-1],[-1,1137,3122,3290,3282,3226,3282,3290,3282,3290,3282,3226,3282,3290,3122,997,-1],[-1,2265,2369,3282,3178,3234,3178,3282,3178,3282,3178,3234,3178,3282,2229,2125,-1],[-1,1137,3122,3290,3282,3226,3282,3290,3282,3290,3282,3226,3282,3290,3122,997,-1],[-1,-1,2369,3282,3290,3282,3290,3282,3178,3282,3290,3282,3290,3282,2229,-1,-1],[-1,-1,-1,3226,3282,3226,3282,3226,3234,3226,3282,3226,3282,3226,-1,-1,-1],[-1,-1,-1,-1,265,3282,3290,3282,3178,3282,3290,3282,125,-1,-1,-1,-1],[-1,-1,-1,-1,-1,3226,3282,3290,3282,3290,3282,3226,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,2354,3122,2354,3122,2354,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1122,2250,1122,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]],.b3 25 20 0 0 754 24 49 74 [] [(4,205),(11,494),(12,565),(13,501),(14,565),(15,494),(19,494),(20,373),(24,373),(25,490),(28,565),(34,565),(36,140),(37,501),(43,501),(44,0),(46,565),(52,565),(55,501),(56,373),(60,373),(61,437),(65,494),(66,565),(67,501),(68,565),(69,455),(76,125)] [(2,189),(3,137),(4,118),(5,122),(6,128),(10,189),(16,95),(26,163),(27,129),(35,77),(36,118),(44,64),(45,129),(53,0),(54,131),(64,80),(70,95),(74,118),(75,120),(76,64),(77,122),(78,64)] [(2,133),(3,135),(4,93),(5,138),(6,130),(10,124),(16,71),(26,123),(27,90),(35,80),(36,93),(44,0),(45,141),(53,71),(54,101),(64,71),(70,71),(74,115),(75,64),(76,0),(77,80),(78,130)] [[-1,-1,-1,-1,-1,-1,394,342,-1,327,333,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,683,754,702,754,702,693,687,693,622,-1,-1,-1,-1],[-1,-1,-1,683,754,690,754,683,562,679,660,608,660,618,-1,-1,-1],[-1,-1,683,754,702,683,687,693,679,754,702,728,687,728,657,-1,-1],[-1,-1,754,694,638,694,623,629,754,690,638,642,623,642,660,653,-1],[-1,623,690,754,702,683,687,693,690,754,702,683,687,693,596,728,-1],[-1,694,754,694,638,694,623,694,754,664,574,565,559,565,660,664,163],[269,683,690,696,683,754,702,754,702,728,687,693,583,468,532,728,77],[-1,694,504,683,754,690,754,694,269,664,660,596,660,589,536,642,-1],[269,696,574,453,612,683,685,696,687,629,687,728,664,728,618,629,0],[271,694,645,694,630,694,616,694,660,608,610,642,612,642,660,565,-1],[-1,696,612,683,685,683,687,696,596,683,685,629,687,629,596,437,-1],[-1,632,645,694,630,694,623,568,660,619,621,565,623,565,660,-1,-1],[-1,-1,625,696,685,696,687,629,596,683,685,629,687,629,532,-1,-1],[-1,-1,-1,619,645,581,645,565,491,589,660,596,660,550,-1,-1,-1],[-1,-1,-1,-1,612,683,685,683,687,629,687,629,519,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,243,245,-1,247,189,-1,-1,-1,-1,-1,-1]],.b3 26 12 0 0 2300 25 51 77 [] [(3,248),(4,355),(5,238),(11,311),(12,110),(14,108),(15,318),(19,311),(25,307),(27,197),(28,94),(34,94),(35,112),(36,252),(44,105),(45,205),(46,94),(52,94),(53,0),(55,311),(61,254),(65,311),(66,110),(68,108),(69,272),(75,174),(76,232),(77,177)] [(2,185),(3,246),(4,209),(5,236),(6,133),(10,248),(16,122),(26,202),(27,244),(35,167),(36,143),(44,0),(45,244),(53,55),(54,203),(64,126),(70,87),(74,96),(75,213),(76,125),(77,216),(78,41)] [(1,1982),(2,1490),(3,598),(4,253),(5,600),(6,1446),(7,1831),(17,1823),(26,1575),(27,609),(35,716),(36,0),(44,45),(45,529),(53,425),(54,1327),(63,1857),(73,1870),(74,1437),(75,612),(76,268),(77,626),(78,1404)] [[-1,-1,-1,-1,-1,433,540,601,484,591,488,371,-1,-1,-1,-1,-1],[-1,-1,-1,-1,496,603,520,547,503,564,527,554,451,-1,-1,-1,-1],[-1,-1,-1,559,557,520,547,566,-1,492,553,516,557,440,-1,-1,-1],[-1,-1,559,492,599,482,330,227,555,279,513,415,522,405,520,-1,-1],[-1,445,555,498,498,488,562,319,342,513,478,351,355,341,485,509,-1],[-1,555,454,492,599,482,461,551,399,478,340,303,410,293,318,474,314],[-1,454,555,496,558,520,562,450,454,439,500,463,490,387,373,307,307],[496,555,559,313,496,557,521,551,502,518,481,508,405,-1,376,362,272],[449,514,-1,559,358,359,461,568,480,571,454,310,230,405,-1,456,167],[496,555,437,-1,422,524,436,527,433,531,513,534,359,310,474,421,160],[455,454,555,407,524,436,527,397,308,403,520,432,523,379,439,254,-1],[408,555,454,418,476,421,415,498,203,366,311,341,399,344,272,309,-1],[-1,514,555,465,377,468,516,457,220,126,366,318,232,321,327,87,-1],[-1,-1,514,418,476,421,475,135,398,190,307,229,310,232,341,-1,-1],[-1,-1,-1,437,524,436,527,398,-1,398,467,379,470,359,-1,-1,-1],[-1,-1,-1,-1,407,524,436,527,368,485,397,488,313,-1,-1,-1,-1],[-1,-1,-1,-1,-1,270,328,445,390,448,273,218,-1,-1,-1,-1,-1]],.b3 27 18 0 0 1443 26 53 80 [] [(3,190),(4,254),(5,182),(11,199),(15,168),(19,152),(25,101),(27,190),(35,112),(36,189),(44,49),(45,190),(53,0),(55,152),(61,48),(65,168),(69,98),(75,158),(76,174),(77,161)] [(1,1235),(2,1060),(3,360),(4,41),(5,353),(6,989),(7,1092),(17,1078),(26,1132),(27,321),(35,321),(36,359),(44,298),(45,417),(53,305),(54,1181),(63,1188),(73,1204),(74,1012),(75,348),(76,0),(77,370),(78,1005)] [(3,189),(4,254),(5,181),(11,94),(15,87),(19,111),(25,107),(27,189),(35,112),(36,189),(44,49),(45,189),(53,0),(55,135),(61,78),(65,118),(69,72),(75,158),(76,174),(77,161)] [[-1,-1,-1,-1,1425,1489,1417,1242,543,1179,1282,1346,1274,-1,-1,-1,-1],[-1,-1,-1,1434,1259,559,240,1403,1228,1291,209,1268,1332,1260,-1,-1,-1],[-1,-1,1387,1212,512,193,505,1141,1336,1161,1277,1322,1386,1314,1246,-1,-1],[-1,1425,1250,550,575,543,1179,1282,-1,1347,1331,511,575,503,1300,1204,-1],[-1,1424,1249,549,613,542,1178,1281,1268,1284,1109,488,552,480,1038,1233,1190],[-1,1425,1250,607,671,599,1179,1282,1322,1235,1060,495,559,487,989,1092,1244],[-1,511,1387,1371,1435,1363,585,1141,1321,1108,504,89,401,1037,1140,399,1181],[549,569,1380,1403,1442,1370,1349,1333,1322,1260,139,451,1087,1190,-1,1126,1132],[607,1333,1387,-1,1394,1458,1396,1282,560,1284,1259,1266,1253,-1,1176,1180,417],[1371,1340,-1,1403,1211,547,199,1372,1293,516,1300,1236,1252,1239,1230,369,354],[1378,511,1356,1164,500,152,522,1157,1305,1113,489,1290,1306,1293,419,346,-1],[1377,1394,1202,538,495,560,1195,465,1237,1316,1124,479,495,482,1117,353,-1],[1378,1393,1201,537,533,559,1194,1229,1188,1253,1061,456,472,459,1054,-1,-1],[-1,1394,1349,575,591,578,1279,1236,-1,1204,1012,463,479,466,1005,-1,-1],[-1,-1,1356,1339,1355,1342,1286,1157,1252,1060,396,48,418,1053,-1,-1,-1],[-1,-1,-1,1372,1362,1349,168,1302,1173,446,98,468,1103,-1,-1,-1,-1],[-1,-1,-1,-1,1362,1378,1365,1173,528,1163,1179,1166,-1,-1,-1,-1,-1]]]
set_option maxRecDepth 200000 in
private def h3_f2_menus2 : List (List Nat) := [[],[],[],[],[],[5],[6],[7],[8],[26],[9],[5,10],[11],[6,12],[27],[7,28],[13],[5,8,15],[14],[],[6,29],[9,30],[31],[],[32],[11,33],[8,34],[6,12,16],[17],[],[18],[7,19,28],[9,20],[13,21],[6,22],[],[23],[14,24],[11,25],[],[],[5,6,12,29],[],[9,30],[8,27],[31],[],[],[6],[26,32],[13],[11,33],[],[5,8,15,34],[9],[6,7,12,16],[14],[17],[],[],[],[18],[6,8,29],[7,19,28],[11],[5,9,20,30],[],[13,21],[31],[6,12,22,26],[],[],[],[23],[27,32],[14,24],[6,9],[5,11,25,33],[],[],[8,34]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s1 : checkS1 h3_f2_pins 4096 512672 h3_f2_rows1 h3_f2_cols1 h3_f2_forbMs h3_f2_domMs h3_f2_bands1 h3_f2_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_gap1 : (decide (sumI h3_f2_rows1 + sumI h3_f2_cols1 + sumElem (fun b => b.mX + b.mY) h3_f2_bands1 - 4096 * (4 * (298863 + 1)) ≤ 512672)) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_dm : checkDomMasks h3_f2_domL h3_f2_domMs = true := by rfl
private theorem h3_f2_ok_domL : h3_f2_domL.length = 81 := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_nb : checkS2NoBands h3_f2_pins 1 h3_f2_rows2 h3_f2_cols2 h3_f2_domL h3_f2_bands2 h3_f2_menus2 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_b0 : (h3_f2_bands2.take 15).all (fun b => b.verify h3_f2_pins h3_f2_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_b1 : ((h3_f2_bands2.drop 15).take 11).all (fun b => b.verify h3_f2_pins h3_f2_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_b2 : (((h3_f2_bands2.drop 15).drop 11).take 2).all (fun b => b.verify h3_f2_pins h3_f2_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_b3 : ((((h3_f2_bands2.drop 15).drop 11).drop 2).take 2).all (fun b => b.verify h3_f2_pins h3_f2_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_b4 : (((((h3_f2_bands2.drop 15).drop 11).drop 2).drop 2).take 2).all (fun b => b.verify h3_f2_pins h3_f2_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_b5 : ((((((h3_f2_bands2.drop 15).drop 11).drop 2).drop 2).drop 2).take 2).all (fun b => b.verify h3_f2_pins h3_f2_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_s2_b6 : ((((((h3_f2_bands2.drop 15).drop 11).drop 2).drop 2).drop 2).drop 2).all (fun b => b.verify h3_f2_pins h3_f2_domL 1) = true := by rfl
private theorem h3_f2_ok_s2 : checkS2 h3_f2_pins 1 h3_f2_rows2 h3_f2_cols2 h3_f2_domL h3_f2_bands2 h3_f2_menus2 = true :=
  checkS2_of_parts h3_f2_ok_s2_nb (list_all_of_take_drop 15 _ h3_f2_ok_s2_b0 (list_all_of_take_drop 11 _ h3_f2_ok_s2_b1 (list_all_of_take_drop 2 _ h3_f2_ok_s2_b2 (list_all_of_take_drop 2 _ h3_f2_ok_s2_b3 (list_all_of_take_drop 2 _ h3_f2_ok_s2_b4 (list_all_of_take_drop 2 _ h3_f2_ok_s2_b5 h3_f2_ok_s2_b6))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f2_ok_tot2 : (decide (sumI h3_f2_rows2 + sumI h3_f2_cols2 + sumElem BandAny.margin h3_f2_bands2 < 1 * (4 * (298863 + 1)))) = true := by rfl
private theorem h3_f2_kill (q : Bij81) (ob : ObeysPins h3_f2_pins q.f) (hforb : ∀ i, i < 81 → (nthD h3_f2_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298863 + 1) :=
  kill_by_S1S2 h3_f2_ok_s1 (of_decide_eq_true h3_f2_ok_gap1) h3_f2_ok_dm h3_f2_ok_domL h3_f2_ok_s2 (of_decide_eq_true h3_f2_ok_tot2) (by decide) (by decide) q ob hforb

private def h3_f3_pins : List (Nat × Nat) := [(19,62),(23,54),(29,79),(35,72),(39,71),(47,80),(59,0),(71,8),(79,9)]
private def h3_f3_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h3_f3_rows1 : List Int := [60627652,63249092,64199364,66804926,65018564,68016024,65182404,68344362,63633646,73516768,48958611,81122198,49894075,73847477,79964901,79980289,46350989,87638129,49808825,94699520,78936404,74790727,47493169,107806720,70017165,75708323,80349421,88787896,42425052,144588800,44292828,86401755,79652776,73642638,84048210,192413696,49223907,76823332,81519091,147865600,60627652,95446102,60627652,83600233,90285279,62942776,60627652,193462272,65182404,87461626,67573987,85075981,60627652,88692476,73393251,94654216,70719715,60147611,60627652,235405312,60627652,61654939,89759001,86959777,73848033,92782182,60627652,83375960,68447801,96707820,60627652,225968128,60627652,68116562,91667420,86356266,73820617,95892817,60627652,164249600,80397829]
private def h3_f3_cols1 : List Int := [0,26181756,-374237,-13818708,-17941511,-13815981,-274987,26686643,0,0,-9195816,-29419863,-39771326,-42867902,-39771326,-29356350,-8985951,26730519,-374237,-29423015,-45702334,-53140164,-55319236,-53140164,-45702334,-29301950,-253171,-13815981,-39771326,-53140164,-57973444,-59300548,-57973444,-53140164,-39771326,-13360058,-17942042,-42867902,-55319236,-59300548,-60627652,-59300548,-55319236,-42867902,-17522770,-13815981,-39771326,-53140164,-57973444,-59300548,-57973444,-53140164,-39771326,-13360058,0,-29397563,-45702334,-53140164,-55319236,-53140164,-45702334,-29276497,0,26520607,-9100228,-29368959,-39771326,-42867902,-39768599,-29304322,-8890364,0,0,26343619,-99250,-13718862,-17765710,-13716135,0,0,0]
set_option maxRecDepth 200000 in
private def h3_f3_bands1 : List Band1 := [⟨6,8192,(-44),(-58),[5,11,17,41,53,65,77],[59,71,35,29,47,23],[[175801,2213761,1745002,2213761,2197690,2213761,1719550,2229831,0],[2145965,2178733,2227794,2243864,1868209,1719576,0,510282,16071],[2515012,2388200,2515012,2099983,1782915,2531083,0,2612911,2612911],[8528591,8528591,8528591,5790662,4803176,6199198,0,8555496,8626490],[3843247,3843247,3843247,1163769,0,1390080,3892086,3941146,3941146],[2514188,2514188,2481420,0,2415884,16061,2513783,2612087,2579319],[11237315,11237315,10954371,7893024,6868506,7969777,0,11335214,11302446]],[[419272,2473381,2312232,2473381,2440630,2473381,2440630,2473381,0],[0,769765,1319834,2459922,2830788,3505771,3344622,3705629,3738380],[809237,809237,809237,619865,0,809237,841988,809237,841988],[4018526,4051278,3628003,1124282,0,1397076,3974060,4051278,4084029],[2879271,2879271,2879271,2879271,2879271,0,2879271,2912022,2912022],[3525430,3525430,3427126,1018760,0,1030583,3459877,3558181,3558181],[4197411,4197411,3812211,1001870,0,1139190,3813680,4230162,4230162]],[[0],[175801,2213761,1745002,2213761,2197690,2213761,1719550,2229831,0],[2321766,4359726,4392494,4441555,4457625,4441555,4457625,4441555,4457625,4457625,4473695,4098040,3949407,2229832,2740113,2245902,16071],[4836778,6874738,6907506,6956567,6972637,6956567,6972637,6956567,6972638,7005405,7054466,7070536,7070536,7070536,7070536,7070536,7070536,7086606,7086606,6710951,6562318,5353024,5353024,4858813,2628982],[13365369,15403329,15436097,15485158,15501228,15501228,15501228,15501228,15501229,15533996,15583057,15599127,15599127,15599127,15599127,15599127,15599128,15631895,15680956,15697026,15697026,15697026,15697026,15697026,15697026,15713096,15713096,15337441,15188808,13979514,13979514,13485303,11255472],[17208616,19246576,19279344,19328405,19344475,19344475,19344475,19344475,19344476,19377244,19426304,19442374,19442374,19442374,19442374,19442375,19475143,19524203,19540273,19540273,19540273,19540273,19540273,19540274,19573042,19622102,19638172,19638172,19638172,19638172,19638172,19638172,19654242,19654242,19654242,19278587,19129954,17920660,17920660,17426449,15196618],[19722804,21760764,21793532,21842593,21858663,21858663,21858663,21858663,21858664,21891432,21940492,21956562,21956562,21956562,21956562,21956563,21989331,22038391,22054461,22054461,22054461,22054461,22054462,22087230,22136290,22152360,22152360,22152360,22152360,22152360,22152361,22185129,22234189,22250259,22250259,22250259,22250259,22250259,22250259,22266329,22266329,22266329,22233561,21857906,21709273,20532747,20499979,20005768,17775937],[30960119,32998079,33030847,33079908,33095978,33095978,33095978,33095978,33095979,33128747,33177807,33193877,33193877,33193877,33193877,33193878,33226646,33275706,33291776,33291776,33291776,33291776,33291777,33324545,33373605,33389675,33389675,33389675,33389675,33389676,33422444,33471504,33487574,33487574,33487574,33487574,33487574,33487575,33520343,33569403,33585473,33585473,33585473,33585473,33585473,33585473,33601543,33601543,33601543,33568775,33536007,33160352,33011719,31835193,31802425,31308214,29078383]],[[0],[419272,2473381,2312232,2473381,2440630,2473381,2440630,2473381,0],[419272,2473381,3243146,3793215,4933303,5304169,5979152,5818003,6179010,6211761,6179010,6211761,6179010,6211761,6179010,6211761,3738380],[1228509,3282618,4052383,4602452,5742540,6113406,6788389,6788389,6988247,7020998,7020998,7020998,7020998,7020998,7020998,7053749,7020998,7053749,7020998,7053749,7020998,7053749,7020998,7053749,4580368],[5247035,7301144,8070909,8620978,9761066,10131932,10806915,10839667,11006773,11039525,11072276,11072276,11072276,11072276,11072276,11072276,11105027,11105027,11105027,11105027,11105027,11105027,11105027,11137778,11105027,11137778,11105027,11137778,11105027,11137778,11105027,11137778,8664397],[8126306,10180415,10950180,11500249,12640337,13011203,13686186,13718938,13886044,13918796,13951547,13951547,13951547,13951547,13951547,13951547,13984298,13984298,13984298,13984298,13984298,13984298,13984298,14017049,14017049,14017049,14017049,14017049,14017049,14017049,14049800,14049800,14049800,14049800,14049800,14049800,14049800,14049800,14049800,14049800,11576419],[11651736,13705845,14475610,15025679,16165767,16536633,17211616,17244368,17411474,17444226,17476977,17476977,17476977,17476977,17476977,17476977,17509728,17509728,17509728,17509728,17509728,17509728,17509728,17542479,17542479,17542479,17542479,17542479,17542479,17542479,17575230,17575230,17575230,17575230,17575230,17575230,17575230,17607981,17607981,17607981,17607981,17607981,17607981,17607981,17607981,17607981,17607981,17607981,15134600],[15849147,17903256,18673021,19223090,20363178,20734044,21409027,21441779,21608885,21641637,21674388,21674388,21674388,21674388,21674388,21674388,21707139,21707139,21707139,21707139,21707139,21707139,21707139,21739890,21739890,21739890,21739890,21739890,21739890,21739890,21772641,21772641,21772641,21772641,21772641,21772641,21772641,21805392,21805392,21805392,21805392,21805392,21805392,21805392,21838143,21838143,21838143,21838143,21838143,21838143,21838143,21838143,21838143,21838143,21838143,21838143,19364762]],33291777,21739890⟩,⟨8,16384,(-36),(-32),[7,15,31,55,63],[71,79,39,47,23],[[175801,2049904,1597203,2065961,1869353,2065961,1597203,2049904,0],[145939,0,129961,83516,129961,67458,146019,6170,145939],[1757792,1703536,1741813,1719594,1267638,1703615,0,1703536,1757792],[5803430,5076711,5787452,3942924,2711417,4379414,0,5749174,5803430],[1757792,1703536,1741814,1719594,1654058,1703615,0,1703536,1757792]],[[419272,2292843,2136472,2308901,2112293,2308901,2106242,2292843,0],[156371,0,172429,141975,346047,296569,362105,430148,458152],[397000,347522,384142,481101,0,537198,510982,630738,698781],[3171829,2952853,3305408,1264928,0,1362394,3417513,2512102,3473610],[49478,0,65536,133579,124140,189676,217680,283216,351259]],[[0],[175801,2049904,1597203,2065961,1869353,2065961,1597203,2049904,0],[321740,2195843,2049904,2211900,2133420,2211900,2149477,2195923,2149477,2211980,2133420,2211980,2117362,2211900,2056074,2195843,145939],[2079532,3953635,3899379,3969692,3915437,3969692,3931494,3953715,3931494,3969772,3915517,3969772,3931574,3969692,3931574,3953715,3931494,3969772,3915516,3969772,3915436,3969692,3899379,3953635,1903731],[7882962,9757065,9702809,9773122,9718867,9773122,9734924,9757145,9734924,9773202,9718947,9773202,9735004,9773122,9735004,9757145,9734924,9773202,9718947,9773202,9735004,9773122,9735004,9757145,9734924,9773202,9718946,9773202,9718866,9773122,9702809,9757065,7707161],[9640754,11514857,11460601,11530914,11476659,11530914,11492716,11514937,11492716,11530994,11476739,11530994,11492796,11530914,11492796,11514937,11492716,11530994,11476739,11530994,11492796,11530914,11492796,11514937,11492716,11530994,11476739,11530994,11492796,11530914,11492796,11514937,11492716,11530994,11476738,11530994,11476658,11530914,11460601,11514857,9464953]],[[0],[419272,2292843,2136472,2308901,2112293,2308901,2106242,2292843,0],[575643,2449214,2292843,2465272,2434818,2638890,2589412,2654948,2722991,2750995,2739049,2767053,2739049,2767053,2722991,2750995,458152],[972643,2846214,2796736,2862272,2930315,3035890,2986412,3051948,3119991,3147995,3176088,3204092,3269628,3337671,3288193,3353729,3421772,3449776,3437830,3465834,3437830,3465834,3421772,3449776,1156933],[4144472,6018043,5968565,6151622,6102144,6207719,6235723,6341298,6291820,6357356,6425399,6453403,6481496,6509500,6575036,6643079,6593601,6659137,6727180,6755184,6743238,6811281,6839285,6867289,6895382,6923386,6911440,6939444,6911440,6939444,6895382,6923386,4630543],[4193950,6067521,6018043,6201100,6151622,6257197,6285201,6390776,6341298,6406834,6474877,6502881,6530974,6558978,6624514,6692557,6643079,6708615,6776658,6804662,6832755,6860759,6926295,6994338,6944860,7010396,7078439,7106443,7094497,7162540,7190544,7218548,7246641,7274645,7262699,7290703,7262699,7290703,7246641,7274645,4981802]],11476739,6643079⟩,⟨9,24576,(-56),(-56),[8,17,26,44,53,62,80],[71,35],[[175800,3428886,3232278,3434340,3434340,3434340,3232278,3426159,0],[258031,61423,204789,53243,53243,45062,45062,0,45062],[355803,159195,302561,204257,249318,151014,0,48409,142833],[4333821,3562557,4280578,3325314,2781935,3347130,0,3507170,4120851],[8806263,8707959,8675627,8654716,8699778,8601474,0,8548231,8593293],[3759161,3004553,3705918,3232202,2787127,3495021,0,2862762,3546191],[311274,212970,210164,159727,204789,106485,8181,0,98304]],[[419272,3669100,3609018,3677281,3677281,3674554,3623960,3669100,0],[65552,76460,73733,71006,68279,0,62825,12231,57371],[384133,38060,0,375952,373225,370498,268315,317177,362317],[1452699,1449972,1436337,785486,0,882009,1436337,1339357,1430883],[4042744,4040017,3709866,1155292,0,4029109,3797338,4023655,4020928],[889461,791157,884007,524288,0,521561,873099,672786,867645],[380254,82047,0,372073,369346,366619,268315,361165,358438]],[[0],[175800,3428886,3232278,3434340,3434340,3434340,3232278,3426159,0],[433831,3686917,3490309,3692371,3692371,3692371,3639129,3684190,3487583,3630948,3479402,3479402,3479402,3479402,3426159,3471221,45062],[789634,4042720,3846112,4048174,4048174,4048174,3994932,4039993,3941690,3986751,3888447,3933509,3835205,3880266,3781963,3827024,3728720,3773782,3675478,3720539,3622235,3622235,3568992,3614054,187895],[5123455,8376541,8179933,8381995,8381995,8381995,8328753,8373814,8275511,8320572,8222268,8267330,8169026,8214087,8115784,8160845,8062541,8107603,8009299,8054360,7956056,8001117,7902814,7947875,7849571,7894633,7796329,7841390,7743086,7743086,7689843,7734905,4308746],[13929718,17182804,17084500,17188258,17188258,17188258,17135016,17180077,17081774,17126835,17028531,17073593,16975289,17020350,16922047,16967108,16868804,16913866,16815562,16860623,16762319,16807381,16709077,16754138,16655834,16700896,16602592,16647653,16549349,16594411,16496107,16541168,16442864,16487926,16389622,16434683,16336379,16336379,16283136,16328198,12902039],[17688879,20941965,20843661,20947419,20947419,20947419,20894177,20939238,20840935,20885996,20787692,20832754,20734450,20779511,20681208,20726269,20627965,20673027,20574723,20619784,20521480,20566542,20468238,20513299,20414995,20460057,20361753,20406814,20308510,20353572,20255268,20300329,20202025,20247087,20148783,20193844,20095540,20140602,20042298,20087359,19989055,20034117,19935813,19980874,19882570,19882570,19829327,19874389,16448230],[18000153,21253239,21154935,21258693,21258693,21258693,21205451,21250512,21152209,21197270,21098966,21144028,21045724,21090785,20992482,21037543,20939239,20984301,20885997,20931058,20832754,20877816,20779512,20824573,20726269,20771331,20673027,20718088,20619784,20664846,20566542,20611603,20513299,20558361,20460057,20505118,20406814,20451876,20353572,20398633,20300329,20345391,20247087,20292148,20193844,20238906,20140602,20185663,20087359,20132421,20034117,20079178,19980874,19980874,19927631,19972693,16546534]],[[0],[419272,3669100,3609018,3677281,3677281,3674554,3623960,3669100,0],[484824,3734652,3745560,3742833,3753741,3753741,3751014,3748287,3745560,3742833,3740106,3737379,3734652,3731925,3681331,3726471,57371],[868957,4118785,4129693,4126966,4137874,4137874,4135147,4132420,4129693,4126966,4124239,4121512,4118785,4116058,4113331,4110604,4107877,4105150,4102423,4099696,4096969,4094242,4043648,4088788,419688],[2321656,5571484,5582392,5579665,5590573,5590573,5587846,5585119,5582392,5579665,5576938,5574211,5571484,5568757,5566030,5563303,5560576,5557849,5555122,5552395,5549668,5546941,5544214,5541487,5538760,5536033,5533306,5530579,5527852,5525125,5474531,5519671,1850571],[6364400,9614228,9625136,9622409,9633317,9633317,9630590,9627863,9625136,9622409,9619682,9616955,9614228,9611501,9608774,9606047,9603320,9600593,9597866,9595139,9592412,9589685,9586958,9584231,9581504,9578777,9576050,9573323,9570596,9567869,9565142,9562415,9559688,9556961,9554234,9551507,9548780,9546053,9543326,9540599,5871499],[7253861,10503689,10514597,10511870,10522778,10522778,10520051,10517324,10514597,10511870,10509143,10506416,10503689,10500962,10498235,10495508,10492781,10490054,10487327,10484600,10481873,10479146,10476419,10473692,10470965,10468238,10465511,10462784,10460057,10457330,10454603,10451876,10449149,10446422,10443695,10440968,10438241,10435514,10432787,10430060,10427333,10424606,10421879,10419152,10416425,10413698,10410971,10408244,6739144],[7634115,10883943,10894851,10892124,10903032,10903032,10900305,10897578,10894851,10892124,10889397,10886670,10883943,10881216,10878489,10875762,10873035,10870308,10867581,10864854,10862127,10859400,10856673,10853946,10851219,10848492,10845765,10843038,10840311,10837584,10834857,10832130,10829403,10826676,10823949,10821222,10818495,10815768,10813041,10810314,10807587,10804860,10802133,10799406,10796679,10793952,10791225,10788498,10785771,10783044,10780317,10777590,10774863,10772136,10769409,10766682,7097582]],20619784,10840311⟩,⟨10,16384,(-20),(-18),[9,49,69],[59,79,29,39,19],[[175801,905567,916703,720095,891250,720095,891250,894202,0],[2337104,2348240,2413776,2491075,1834969,2491075,0,2465622,2468574],[535653,538605,262144,65536,0,65536,262144,589824,667123]],[[419272,1208809,1216793,913636,1134191,910909,1153280,1087744,0],[666042,674026,583440,591424,0,610512,544976,527910,535894],[279210,262144,65536,0,65536,198631,133095,141078,149062]],[[0],[175801,905567,916703,720095,891250,720095,891250,894202,0],[2512905,3242671,3253807,3319343,3396642,3407778,3396642,3407778,3371189,3382325,3385277,3382325,3385277,3356872,3359824,3362776,2468574],[3048558,3778324,3789460,3854996,3932295,3943431,3946383,3943431,3946383,3917978,3920930,3986466,4063765,4074901,4063765,4074901,4038312,4049448,4052400,4049448,4052400,4023995,4026947,4029899,3135697]],[[0],[419272,1208809,1216793,913636,1134191,910909,1153280,1087744,0],[1085314,1874851,1882835,1890819,1800233,1808217,1819322,1827306,1761770,1744704,1752687,1763792,1698256,1681190,1689174,1623638,535894],[1364524,2154061,2162045,2170029,2152963,2087427,2098532,2106516,2089450,2023914,2031897,2043002,2025937,1960401,1968384,1976368,1962423,1896887,1904870,1912854,1847318,1830252,1838236,1772700,684956]],3920930,2023914⟩,⟨11,40960,(-56),(-56),[10,21,32,43,54,65,76],[],[[175800,7784303,8147903,8160629,8147903,8160629,8144751,7784303,0],[69847,382749,395475,242325,373175,232933,373175,360448,0],[503253,515979,433898,179048,0,465074,453128,465074,449196],[1363003,833324,815935,1248598,1289535,1324824,0,831146,1283493],[175800,1027494,1014768,916464,490480,916464,989315,976589,0],[9312680,9299954,9287228,9123388,5728750,9097935,0,9249049,9236323],[175800,776694,763968,567360,587402,574675,738515,725789,0]],[[419272,8027244,8390844,8406722,8390844,8406722,8390844,8027244,0],[107761,381351,365473,136326,301960,133599,301960,286082,0],[425841,465863,336514,402350,0,216230,386472,370594,84512],[904305,888427,99009,856670,770675,824914,0,678803,777279],[419272,808278,792399,627087,733421,624360,728886,687212,0],[243231,227353,93810,15878,0,1328,106190,132083,101655],[419272,1057695,1041817,778200,830342,775473,978304,936630,0]],[[0],[175800,7784303,8147903,8160629,8147903,8160629,8144751,7784303,0],[245647,7854150,8217750,8530652,8543378,8556104,8543378,8556104,8540226,8533804,8521078,8533804,8521077,8505199,8144751,7784303,0],[748900,8357403,8721003,9033905,9046631,9059357,9072083,9059357,9072083,9056205,9049783,9037057,9049783,9037056,9021178,9005300,8998878,8986932,8998878,8986151,8970273,8954395,8593947,8233499,449196],[2111903,9720406,10084006,10396908,10409634,10422360,10435086,10422360,10435086,10419208,10412786,10400060,10412786,10400059,10384181,10374607,10361881,10374607,10361881,10349154,10333276,10323702,10311756,10323702,10310975,10295097,10282371,10269644,10253766,10237888,9877440,9516992,1732689],[2287703,9896206,10747900,11111500,11424402,11437128,11449854,11462580,11449854,11462580,11449854,11440280,11427554,11440280,11427554,11414827,11402101,11389375,11402101,11389375,11376649,11363922,11351196,11363922,11351196,11338470,11325743,11313017,11301071,11313017,11300291,11287564,11271686,11258960,11246233,11230355,11214477,10854029,10493581,9516992,1732689],[11600383,19208886,20060580,20424180,20737082,20749808,20762534,20775260,20762534,20775260,20762534,20752960,20740234,20752960,20740234,20727508,20714782,20702055,20714781,20702055,20689329,20676603,20663877,20676602,20663876,20651150,20638424,20625698,20613751,20625697,20612971,20600245,20587519,20574793,20562066,20550120,20562066,20549340,20536614,20523887,20508009,20495283,20482556,20466678,20450800,20090352,19729904,18753315,10969012],[11776183,19384686,20236380,20837274,21200874,21513776,21526502,21539228,21551954,21539228,21551954,21539228,21529654,21516928,21529654,21516928,21504202,21491476,21478750,21491475,21478749,21466023,21453297,21440571,21453296,21440570,21427844,21415118,21402392,21415117,21402391,21389665,21376939,21364213,21352266,21364212,21351486,21338760,21326034,21313308,21300582,21288635,21300581,21287855,21275129,21262403,21249676,21233798,21221072,21208345,21192467,21176589,20816141,20455693,19729904,18753315,10969012]],[[0],[419272,8027244,8390844,8406722,8390844,8406722,8390844,8027244,0],[527033,8135005,8498605,8772195,8788073,8772195,8788073,8772195,8756317,8708682,8692804,8708682,8692804,8676926,8390844,8027244,0],[952874,8560846,8924446,9198036,9238058,9253936,9238058,9253936,9238058,9222180,9174545,9158667,9174545,9158667,9142789,9126911,9079276,9095154,9079276,9063398,9047520,8761438,8475356,8111756,84512],[1857179,9465151,9828751,10102341,10142363,10158241,10142363,10158241,10142363,10126485,10110607,10094728,10078850,10062972,10047094,10031216,10015338,9999459,9983581,9967703,9951825,9935947,9920068,9904190,9888312,9872434,9856555,9840677,9824799,9538717,9252635,8889035,861791],[2276451,9884423,10273429,10637029,10910619,10950641,10966519,10950641,10966519,10950641,10934763,10918885,10903006,10887128,10871250,10855372,10839494,10823616,10807737,10791859,10775981,10760103,10744225,10728346,10712468,10696590,10680712,10664833,10648955,10633077,10617198,10601320,10585441,10569563,10553685,10512011,10225929,9939847,9576247,8889035,861791],[2519682,10127654,10516660,10880260,11153850,11193872,11209750,11193872,11209750,11193872,11177994,11162116,11146238,11130359,11114481,11098603,11082725,11066847,11050969,11035090,11019212,11003334,10987456,10971578,10955699,10939821,10923943,10908065,10892186,10876308,10860430,10844551,10828673,10812795,10796916,10781038,10765160,10749281,10733403,10717524,10701646,10685768,10655340,10613666,10327584,10041502,9677902,8990690,963446],[2938954,10546926,11185349,11574355,11937955,12211545,12251567,12267445,12251567,12267445,12251567,12235689,12219811,12203933,12188055,12172176,12156298,12140420,12124542,12108664,12092786,12076907,12061029,12045151,12029273,12013395,11997516,11981638,11965760,11949882,11934003,11918125,11902247,11886369,11870490,11854612,11838734,11822855,11806977,11791099,11775220,11759342,11743464,11727585,11711707,11695828,11679950,11664072,11633644,11591970,11550296,11264214,10978132,10614532,9927320,8990690,963446]],21402392,11965760⟩,⟨12,16384,(-4),(-16),[11],[59,71,35,47,23],[[262144,65536,0,65536,262144,589824,1048576,1638400,2359296]],[[4194304,3211264,2359296,1638400,1048576,589824,262144,65536,0]],[[0],[262144,65536,0,65536,262144,589824,1048576,1638400,2359296]],[[0],[4194304,3211264,2359296,1638400,1048576,589824,262144,65536,0]],0,0⟩,⟨13,49152,(-48),(-48),[12,25,38,51,64,77],[],[[175800,7554927,7812790,7730364,7736727,7730364,7812790,7554927,0],[527096,479534,514370,0,501644,12726,514370,508007,425689],[826982,909408,839708,568045,205831,650907,0,896682,814364],[1987982,1143383,1887286,1968892,1851828,1981619,0,1115571,1962529],[179495,769319,762956,566348,559985,566348,737504,718415,0],[1002129,995766,786432,196608,0,196608,393216,983040,951224]],[[419272,7797868,8049485,7967060,7979668,7976651,8049485,7797868,0],[479629,476612,454370,406794,422614,0,416310,406794,384553],[564497,960536,577223,308287,0,445607,618020,890719,583478],[533137,510895,72673,491865,358922,485561,0,352279,431563],[441466,1031290,1021775,758158,802926,755431,958262,910225,0],[1043342,1033827,444003,196608,0,196608,786432,964009,941768]],[[0],[175800,7554927,7812790,7730364,7736727,7730364,7812790,7554927,0],[702896,8082023,8339886,8292324,8327160,8257460,8339886,8292324,8327160,8320797,8314434,8244734,8327160,8320797,8238479,7980616,425689],[1529878,8909005,9166868,9249294,9201732,9236568,9166868,9249294,9201732,9236568,9230205,9223842,9154142,9236568,9230205,9223842,9217479,9211116,9141416,9223842,9217479,9135161,9052843,8794980,1240053],[3517860,10896987,11154850,11237276,11189714,11224550,11218186,11237276,11230913,11224550,11218187,11211824,11230913,11224550,11218187,11211824,11205461,11199098,11218187,11211824,11205461,11199098,11192735,11186371,11205461,11199098,11116780,11186371,11180008,11097690,11015372,10757509,3202582],[3697355,11076482,11666306,11924169,12006595,12000232,11993869,11987506,12006595,12000232,11993869,11987506,11981143,12000232,11993869,11987506,11981143,11974780,11968417,11987506,11981143,11974780,11968417,11962054,11955691,11974780,11968417,11962054,11955690,11949327,11942965,11936602,11917513,11923875,11917512,11898423,11816105,11733787,11475924,10757509,3202582],[4699484,12078611,12668435,12926298,13008724,13002361,12995998,12989635,13008724,13002361,12995998,12989635,12983272,13002361,12995998,12989635,12983272,12976909,12970546,12989635,12983272,12976909,12970546,12964183,12957820,12976909,12970546,12964183,12957820,12951457,12945094,12938731,12957820,12951457,12945094,12938730,12932367,12926005,12919642,12900553,12906915,12900552,12881463,12849647,12767329,12685011,12427148,11708733,4153806]],[[0],[419272,7797868,8049485,7967060,7979668,7976651,8049485,7797868,0],[898901,8277497,8529114,8526097,8503855,8456280,8529114,8526097,8503855,8456279,8472099,8392961,8465795,8456279,8434038,8182421,384553],[1463398,8841994,9238033,9489650,9486633,9464391,9416816,9489650,9486633,9464391,9416816,9432635,9353497,9426331,9416816,9394574,9346998,9362818,9283680,9356514,9346998,9324757,9073140,8765899,968031],[1996535,9375131,9771170,10022787,10019770,9997528,9981515,10022787,10019770,9997528,9981515,9978498,9975211,9972194,9949953,9927711,9918196,9908681,9911892,9902377,9880135,9857894,9848379,9838863,9842075,9832559,9810318,9788077,9778561,9756320,9504703,9197462,1399594],[2438001,9816597,10406421,10802460,11054077,11051060,11041545,11019303,11054077,11051060,11041545,11019303,11009788,11006501,11003484,10993969,10971728,10949486,10939971,10943182,10933667,10924152,10901910,10879669,10870154,10873365,10863850,10854334,10832093,10809852,10800337,10790821,10768580,10746339,10736823,10714582,10666545,10414928,10107687,9197462,1399594],[3481343,10859939,11449763,11845802,12097419,12094402,12084887,12075372,12097419,12094402,12084887,12075372,12053130,12049843,12046826,12037311,12027796,12005555,11983313,11986524,11977009,11967494,11957979,11935737,11913496,11916707,11907192,11897677,11888161,11865920,11843679,11834164,11837374,11827859,11818343,11796102,11773861,11764346,11754830,11732589,11710348,11700832,11678591,11656350,11608313,11356696,11049455,10139230,2341362]],12957820,11913496⟩,⟨14,24576,(-40),(-40),[13,27,41,55,69],[],[[175800,855454,757150,560542,560542,560542,731698,803426,0],[440629,90074,244021,0,0,0,0,71728,242884],[440628,342324,244020,145716,0,0,71728,143456,242883],[663813,565509,467205,172293,73989,0,98304,367764,466068],[13856819,13758515,11917843,7900032,6066910,7916539,0,13586222,13659074]],[[419272,1037653,937320,673704,803482,670977,872684,916587,0],[241219,140886,133517,33184,32346,76249,146289,0,12451],[173957,217861,117528,84023,9826,8988,0,43904,87397],[316165,250938,241540,98304,0,43904,142208,185701,120475],[8005973,8049877,5815932,2037300,0,1852449,5665630,7875920,7919413]],[[0],[175800,855454,757150,560542,560542,560542,731698,803426,0],[616429,1296083,1197779,1099475,1001171,1001171,1172327,1244055,975719,1098338,1000034,803426,803426,803426,974582,1046310,242884],[1057057,1736711,1638407,1540103,1441799,1441799,1612955,1684683,1586379,1538966,1440662,1342358,1244055,1315783,1415210,1486938,1388634,1341221,1242917,1046310,1046310,1118038,1217465,1289193,485767],[1720870,2400524,2302220,2203916,2105612,2105612,2276768,2348496,2250192,2202779,2104475,2006171,1907868,1980719,2079023,2150751,2052447,2005034,1906730,1808426,1710123,1782974,1881278,1953006,1854702,1807289,1708985,1512378,1512378,1585229,1683533,1755261,951835],[15577689,16257343,16159039,16060735,15962431,15962431,16133587,16205315,16107011,16059598,15961294,15862990,15764687,15862990,15935842,16007570,15909266,15861853,15763549,15665245,15566942,15665245,15738097,15809825,15711521,15664108,15565804,15467500,15369197,15467500,15540352,15612080,15513776,15466363,15368059,15171452,15171452,15269755,15342607,15414335,14610909]],[[0],[419272,1037653,937320,673704,803482,670977,872684,916587,0],[660491,1278872,1178539,1171170,1070837,1069999,1113903,1183942,1083609,1050104,949771,948933,1018973,1062876,916587,929038,12451],[834448,1452829,1496733,1396400,1389031,1288698,1287860,1357899,1401803,1366269,1267965,1258567,1192930,1236834,1280737,1271339,1171006,1137501,1071864,1062877,1106780,1150273,1003984,1016435,99848],[1150613,1768994,1812898,1747671,1738273,1639969,1630571,1674064,1717968,1682434,1643343,1607809,1509506,1552999,1596902,1587504,1551970,1512879,1444268,1379042,1422945,1466438,1457040,1391814,1323202,1257976,1248988,1292481,1335974,1270748,1202136,1136910,220323],[9156586,9774967,9818871,9862775,9797548,9788150,9689846,9680448,9723941,9767845,9732311,9693220,9657686,9559383,9602876,9646779,9637381,9601847,9562756,9527222,9428919,9472822,9516315,9506917,9471383,9432292,9363681,9298865,9342358,9385851,9376453,9311227,9242615,9177389,9168401,9211894,9255387,9190161,9121549,9056323,8139736]],15566942,9428919⟩,⟨15,32768,(-24),(-26),[14,44,74],[59,29],[[309004,177932,173404,0,210285,0,147952,137730,133203],[98719,207975,135600,131072,0,109257,58518,167774,36702],[3951539,3820467,3929723,3002700,2557625,3255978,0,3780266,3889522]],[[419272,189798,182119,188950,320022,186223,118605,90548,0],[230322,99250,230322,99250,131072,0,131072,0,131072],[1273444,1142372,1273444,524288,0,521561,1174194,882124,1174194]],[[0],[309004,177932,173404,0,210285,0,147952,137730,133203],[407723,516979,444604,440076,309004,418261,367522,476778,345706,341178,268803,378059,246987,315726,305504,300977,169905],[4359262,4468518,4396143,4446702,4374327,4369800,4319061,4428317,4297245,4406501,4334126,4329598,4198527,4307783,4257044,4366300,4235228,4230700,4158325,4267581,4136509,4205248,4195026,4190499,4059427]],[[0],[419272,189798,182119,188950,320022,186223,118605,90548,0],[649594,518522,649594,518522,550344,419272,550344,419272,550344,320870,451094,320022,451094,317295,249677,221620,131072],[1923038,1791966,1923038,1791966,1923038,1791966,1823788,1692716,1823788,1692716,1823788,1692716,1724538,1593466,1724538,1593466,1724538,1495064,1625288,1494216,1625288,1491489,1423871,1395814,1305266]],4198527,1593466⟩,⟨16,32768,(-22),(-24),[15,31,63],[79,47],[[331566,200494,53857,0,131072,16058,12347,143419,155765],[331565,200493,131072,0,12347,143419,12347,24693,155765],[331566,200494,131072,0,12347,143419,12347,24693,155765]],[[721053,589981,397724,420142,314374,262821,144535,38767,0],[721053,589981,496999,445446,314374,275607,169839,38767,0],[721053,589981,496999,445446,314374,275607,144535,38767,0]],[[0],[331566,200494,53857,0,131072,16058,12347,143419,155765],[663131,532059,462638,331566,462637,474985,343913,474984,487331,356259,286837,155766,286838,299184,168112,299184,311530],[994697,863625,794204,663132,794203,806551,675479,806550,818897,687825,618404,487332,618404,630750,499678,630750,643096,512024,442603,311531,442603,454949,323877,454949,467295]],[[0],[721053,589981,397724,420142,314374,262821,144535,38767,0],[1442106,1311034,1218052,1166499,1035427,996660,890892,759820,721053,589981,538428,445446,314374,275607,169839,38767,0],[2163159,2032087,1939105,1887552,1756480,1717713,1611945,1493659,1442106,1336338,1272267,1166499,1035427,996660,890892,814035,721053,615285,551214,445446,314374,275607,169839,38767,0]],487332,1035427⟩,⟨17,65536,(-32),(-32),[16,33,50,67],[],[[175801,8472432,9182661,9241974,9182661,9241974,9182661,8472432,0],[124896,435876,370340,435876,376562,435876,376562,435876,0],[175800,2279279,1748769,2279279,2115439,2279279,1748769,2279279,0],[619135,469074,297677,559821,570194,559821,0,424392,570194]],[[419273,8715372,9425601,9484915,9425601,9484915,9425601,8715372,0],[240366,632289,691603,690130,630816,690130,630816,690130,0],[419272,2522220,2462906,2522220,2358380,2522220,2462906,2522220,0],[643789,584476,61910,584476,583003,584476,0,524570,403424]],[[0],[175801,8472432,9182661,9241974,9182661,9241974,9182661,8472432,0],[300697,8597328,9307557,9618537,9677850,9618537,9677850,9618537,9677850,9618537,9677850,9618537,9677850,9618537,9182661,8472432,0],[476497,8773128,10876607,11586836,11897816,11957129,11897816,11957129,11897816,11957129,11897816,11957129,11897816,11957129,11897816,11957129,11897816,11957129,11897816,11957129,11897816,11461940,10751711,8472432,0],[1095632,9392263,11495742,12205971,12516951,12576264,12516951,12576264,12516951,12576264,12516951,12576264,12516951,12576264,12516951,12576264,12516951,12576264,12516951,12576264,12516951,12527323,12516950,12527323,12516950,12527323,12468010,12527323,12468010,12032134,11321905,9042626,570194]],[[0],[419273,8715372,9425601,9484915,9425601,9484915,9425601,8715372,0],[659639,8955738,9665967,10057890,10117204,10176518,10175045,10176518,10175045,10115731,10175045,10115731,10175045,10115731,9425601,8715372,0],[1078911,9375010,11477958,12188187,12580110,12639424,12698738,12697265,12698738,12697265,12698738,12697265,12698738,12697265,12698738,12697265,12637951,12697265,12637951,12697265,12637951,11947821,11237592,8715372,0],[1722700,10018799,12121747,12831976,13223899,13283213,13342527,13341054,13342527,13341054,13342527,13341054,13342527,13341054,13342527,13341054,13281741,13341054,13281741,13341054,13281741,13280268,13281741,13280268,13281741,13222427,13221835,13162521,13041375,12351245,11641016,9118796,403424]],12516951,13281741⟩,⟨18,24576,(-16),(-16),[17,53],[71,35],[[160571,258875,418602,713514,585508,290596,98304,0,655],[712859,713514,521222,226310,98304,0,98304,393216,552943]],[[145636,243940,342244,440548,538852,319455,221151,98304,0],[538852,416005,317701,98304,0,98304,196608,294912,393216]],[[0],[160571,258875,418602,713514,585508,290596,98304,0,655],[873430,971734,1131461,1426373,1427028,1299022,1106730,811818,713514,811818,1106730,1266457,1138451,843539,651247,552943,553598]],[[0],[145636,243940,342244,440548,538852,319455,221151,98304,0],[684488,782792,881096,979400,1077704,954857,856553,637156,538852,637156,735460,833764,932068,712671,614367,491520,393216]],713514,538852⟩,⟨19,73728,(-32),(-32),[18,37,56,75],[],[[175800,7554927,7857903,7775478,7821977,7775478,7857903,7554927,0],[79213,53059,43287,0,79213,0,79213,96619,79213],[175800,1361775,1187929,1361775,1066863,1361775,1162477,1361775,0],[1372238,1389643,1372238,1358561,1372238,1358561,0,1389643,1415797]],[[419272,7797868,8089622,8007196,8064918,8007196,8089622,7797868,0],[274804,240983,274804,239682,274804,239682,274804,264385,0],[419272,1604716,1427717,1604716,1309804,1604716,1364204,1604716,0],[75816,65397,75816,65397,75816,65397,41203,0,99218]],[[0],[175800,7554927,7857903,7775478,7821977,7775478,7857903,7554927,0],[255013,7634140,7937116,7910962,7901190,7875036,7937116,7910962,7937116,7954522,7937116,7918596,7937116,7954522,7937116,7634140,79213],[430813,7809940,8995915,9298891,9272737,9298891,9272737,9298891,9272737,9298891,9316297,9298891,9316297,9298891,9316297,9298891,9316297,9298891,9316297,9298891,9316297,9298891,8995915,7634140,79213],[1803051,9182178,10368153,10671129,10688534,10671129,10688534,10671129,10688534,10671129,10688535,10714688,10688535,10714688,10688535,10714688,10688535,10714688,10732094,10714688,10732094,10714688,10732094,10714688,10732094,10714688,10732094,10714688,10732094,10714688,10411712,9049937,1495010]],[[0],[419272,7797868,8089622,8007196,8064918,8007196,8089622,7797868,0],[694076,8072672,8364426,8330605,8364426,8329304,8364426,8330605,8364426,8354007,8364426,8329304,8364426,8354007,8089622,7797868,0],[1113348,8491944,9677388,9969142,9935321,9969142,9935321,9969142,9935321,9969142,9958723,9969142,9958723,9969142,9958723,9969142,9958723,9969142,9958723,9969142,9958723,9694338,9402584,7797868,0],[1189164,8567760,9753204,10044958,10034539,10044958,10034539,10044958,10034539,10044958,10034539,10068360,10034539,10068360,10034539,10068360,10034539,10068360,10057941,10068360,10057941,10068360,10057941,10068360,10057941,10068360,10057941,10068360,10057941,9793556,9501802,7897086,99218]],10688535,10034539⟩,⟨20,32768,(-4),0,[],[59,79,39,19],[],[],[[0]],[[0]],(-524288),0⟩,⟨21,49152,(-24),(-24),[20,41,62],[],[[983281,595510,398902,0,243053,176842,373450,544606,790867],[806439,549065,352457,262819,66211,0,196608,810633,744422],[806439,740228,650590,262819,66211,0,196608,786432,744422]],[[890714,566813,367053,2727,166567,0,303540,555905,471441],[728024,724146,524386,200486,3878,0,196608,393216,628774],[724147,720269,520509,196608,0,196608,432167,628775,624897]],[[0],[983281,595510,398902,0,243053,176842,373450,544606,790867],[1789720,1532346,1335738,1246100,1049492,983281,1179889,1793914,1727703,1339932,1143324,1053686,987475,1184083,1355239,1601500,1535289],[2596159,2529948,2440310,2182936,1986328,1896690,1986328,2600353,2534142,2467931,2378293,1990522,1793914,1990522,2580346,2538336,2472125,2275517,2185879,1798108,1970515,2141671,2387932,2345922,2279711]],[[0],[890714,566813,367053,2727,166567,0,303540,555905,471441],[1618738,1614860,1415100,1091200,894592,890714,1087322,1283930,1519488,1195587,995827,671927,795341,752513,949121,1184679,1100215],[2342885,2339007,2335129,2135369,1935609,1815346,2050905,2247513,2243635,2239757,2039997,1716097,1519489,1716097,1951655,2148263,2144385,1820484,1620724,1424116,1420238,1616846,1813454,1809576,1725112]],1793914,1519489⟩,⟨22,40960,(-24),(-24),[21,43,65],[],[[712803,558354,394514,154448,0,163840,391362,528626,606849],[627185,472737,308897,154449,0,78223,215487,379327,606849],[712803,482129,318289,154449,0,163840,301104,464944,606849]],[[604205,532181,394917,163840,0,163840,393794,506385,292694],[604205,373128,209288,72024,0,96455,209047,372887,275308],[671590,768046,604206,163840,0,163840,276432,440272,670226]],[[0],[712803,558354,394514,154448,0,163840,391362,528626,606849],[1339988,1185540,1031091,867252,712803,791026,1018547,1155811,1319652,1165203,1001363,761298,606849,770689,998211,1135475,1213698],[2052791,1898343,1743894,1580055,1425606,1503829,1731350,1868614,2032455,1878006,1714166,1483492,1319652,1483492,1711014,1848278,1926501,1772052,1608212,1368147,1299315,1463155,1605060,1742324,1820547]],[[0],[604205,532181,394917,163840,0,163840,393794,506385,292694],[1208410,1136386,999122,768045,604205,768045,997999,1110590,905068,807489,670225,506385,602841,766681,879272,781693,568002],[1880000,1976456,1904432,1767168,1603328,1439635,1669589,1782180,1878636,1806612,1669348,1438271,1274431,1438271,1668225,1780816,1575294,1477715,1340451,1176611,1273067,1436907,1549498,1451919,1238228]],1319652,1274431⟩,⟨23,90112,(-24),(-24),[22,45,68],[],[[175801,8243056,8739531,8794145,8564769,8794145,8739531,8243056,0],[175800,3655535,3513541,3568154,3600922,3568154,3513541,3655535,0],[175800,2049903,1667610,1962522,1765914,1962522,1689455,2049903,0]],[[419272,8485996,8895090,8949704,8807709,8949704,8895090,8485996,0],[419272,3898476,3756481,3811095,3843863,3811095,3756481,3898476,0],[419272,2292844,2150849,2205462,2008854,2205462,1932396,2292844,0]],[[0],[175801,8243056,8739531,8794145,8564769,8794145,8739531,8243056,0],[351601,8418856,11898591,12395066,12449680,12307686,12449680,12395067,12362299,12395067,12449680,12307686,12449680,12395066,11898591,8243056,0],[527401,8594656,12074391,13948494,14444969,14499583,14357589,14499583,14444970,14412202,14444970,14499583,14357589,14499583,14444970,14412202,14444970,14499583,14357589,14499583,14444969,13948494,11898591,8243056,0]],[[0],[419272,8485996,8895090,8949704,8807709,8949704,8895090,8485996,0],[838544,8905268,12384472,12793566,12848180,12706185,12848180,12793567,12760799,12793567,12848180,12706185,12848180,12793566,12384472,8485996,0],[1257816,9324540,12803744,14677316,15086410,15141024,14999029,15141024,15086411,15053643,15086411,15141024,14999029,15141024,15086411,15053643,15086411,15141024,14999029,15141024,15086410,14677316,12384472,8485996,0]],14357589,14999029⟩,⟨24,32768,4,8,[],[71,47,23],[],[],[[0]],[[0]],(-524288),(-2097152)⟩,⟨25,81920,(-24),(-24),[24,49,74],[],[[175800,1591151,1263471,1507269,1245125,1507269,1347353,1591151,0],[558996,296852,327680,0,243798,0,243798,83882,327680],[802794,558996,802794,475114,147434,243798,0,327680,589824]],[[419272,1834092,1474908,1750210,1488066,1750210,1506412,1834092,0],[349496,105698,200432,21816,197674,0,139646,41948,281556],[677176,479502,655360,327680,0,327680,655360,411562,655360]],[[0],[175800,1591151,1263471,1507269,1245125,1507269,1347353,1591151,0],[734796,2150147,1888003,2066265,1804121,2066265,1906349,2150147,1888003,1918831,1591151,1834949,1591151,1834949,1675033,1918831,327680],[1537590,2952941,2709143,2952941,2690797,2869059,2709143,2952941,2709143,2952941,2690797,2721625,2393945,2656089,2496173,2739971,2477827,2721625,2393945,2424773,2180975,2424773,2264857,2508655,917504]],[[0],[419272,1834092,1474908,1750210,1488066,1750210,1506412,1834092,0],[768768,2183588,1939790,2099706,1855908,2099706,1855908,2183588,1939790,2115648,1855908,2031766,1834092,2031766,1876040,2115648,281556],[1445944,2860764,2663090,2838948,2595150,2776882,2579208,2860764,2663090,2838948,2595150,2771008,2511268,2838948,2595150,2838948,2595150,2771008,2511268,2687126,2531400,2771008,2531400,2771008,936916]],2393945,2511268⟩,⟨26,49152,(-24),(-24),[25,51,77],[],[[1035363,926678,336854,127519,0,114793,311401,846176,960969],[1035362,913951,324127,127519,0,114793,311401,846176,960969],[1035363,895117,305293,108685,0,114793,311401,846176,942135]],[[1283424,1162026,627251,0,279092,404067,600675,1110778,959227],[1034485,882934,348159,151551,0,155128,321583,831686,680135],[1166079,1321207,786432,196608,0,196608,483331,993433,1118408]],[[0],[1035363,926678,336854,127519,0,114793,311401,846176,960969],[2070725,1962040,1840629,1250805,1054197,1150156,1346764,1881539,1996332,1887647,1297823,1088488,960969,1157577,1692352,1807145,1921938],[3106088,2997403,2875992,2735746,2145922,2185519,2382127,2916902,3031695,2923010,2782764,2192940,1996332,2192940,2727715,2842508,2957301,2829782,2239958,2030623,2003753,2538528,2653321,2768114,2864073]],[[0],[1283424,1162026,627251,0,279092,404067,600675,1110778,959227],[2317909,2196511,2044960,1510185,1313577,1438552,1635160,2145263,1993712,1842161,1307386,1110778,1265906,1432361,1942464,1790913,1639362],[3483988,3639116,3517718,3366167,2831392,2634784,2801240,3311342,3466470,3314919,3163368,2628593,2431985,2628594,3138696,3263671,3112120,2960569,2425794,2259339,2425795,2935897,3060872,2909321,2757770]],1996332,2431986⟩,⟨27,73728,(-24),(-24),[26,53,80],[],[[382920,336475,71046,0,99687,53242,348154,396357,496044],[283233,382920,311874,46445,0,99687,147890,442802,396357],[382921,234293,71047,0,99688,53243,247578,396358,496045]],[[560475,418984,331828,36916,181134,39643,0,18801,163019],[397456,541674,246762,159606,18115,162333,181133,141491,0],[560475,418985,331828,36916,181134,39643,0,18801,163019]],[[0],[382920,336475,71046,0,99687,53242,348154,396357,496044],[666153,765840,719395,648349,382920,482607,631387,825722,779277,878964,807918,542489,496044,790956,839159,938846,892401],[1049074,1148761,1102316,1031270,882642,865528,1014308,1208643,1162198,1261885,1215440,1144394,878965,1173877,1222080,1321767,1275322,1375009,1303963,1038534,1187314,1287001,1335204,1434891,1388446]],[[0],[560475,418984,331828,36916,181134,39643,0,18801,163019],[957931,1102149,960658,873502,578590,722808,741608,701966,560475,704693,409781,322625,181134,325352,344152,304510,163019],[1518406,1662624,1521134,1433977,1292487,1283283,1302083,1262441,1120951,1265168,1123678,1036521,741610,885827,904627,864985,723495,867712,572800,485644,344153,488371,507171,467529,326038]],878965,741610⟩,⟨28,49152,(-16),(-16),[27,55],[],[[2442292,2638900,3144138,2683333,2242142,2683333,0,2561658,2365050],[779088,582480,657413,460805,657413,196608,0,196608,701846]],[[369902,451376,647984,556217,0,510425,535962,339354,142746],[505238,308630,112022,137559,288375,91767,0,196608,278082]],[[0],[2442292,2638900,3144138,2683333,2242142,2683333,0,2561658,2365050],[3221380,3417988,3923226,3726618,3801551,3604943,3801551,3340746,3144138,3340746,3845984,3385179,3022463,3385179,2758266,3263504,3066896]],[[0],[369902,451376,647984,556217,0,510425,535962,339354,142746],[875140,956614,1153222,1061455,864847,1015663,1041200,844592,647984,844592,926066,834299,707033,788507,814044,617436,420828]],3144138,647984⟩,⟨29,114688,(-16),(-16),[28,57],[],[[10618230,10159478,10618230,11076982,11011446,11076982,10618230,10159478,0],[0,4626615,4167863,3709111,3774647,3709111,4167863,4626615,4167863]],[[419272,10402418,10861170,11319922,11254386,11319922,10861170,9632876,0],[419272,5045356,4586604,4127852,4193388,4127852,4586604,5045356,0]],[[0],[10618230,10159478,10618230,11076982,11011446,11076982,10618230,10159478,0],[10618230,15244845,14786093,15244845,15703597,15638061,15703597,15244845,14786093,15244845,15703597,15638061,15703597,15244845,14786093,14327341,4167863]],[[0],[419272,10402418,10861170,11319922,11254386,11319922,10861170,9632876,0],[838544,10821690,15447774,15906526,16365278,16299742,16365278,15906526,15447774,15906526,16365278,16299742,16365278,15906526,14678232,9632876,0]],14786093,15447774⟩,⟨30,32768,0,(-2),[],[59,29],[],[],[[0]],[[0]],0,(-131072)⟩,⟨31,122880,(-16),(-16),[30,61],[],[[9831798,9340278,9831798,10323318,10192246,10323318,9831798,9340278,0],[0,4167863,3676343,3184823,3315895,3184823,3676343,4167863,3676343]],[[419272,9583218,10074738,10566258,10435186,10566258,10074738,9174124,0],[419272,4586604,4095084,3603564,3734636,3603564,4095084,4586604,0]],[[0],[9831798,9340278,9831798,10323318,10192246,10323318,9831798,9340278,0],[9831798,13999661,13508141,13999661,14491181,14360109,14491181,13999661,13508141,13999661,14491181,14360109,14491181,13999661,13508141,13016621,3676343]],[[0],[419272,9583218,10074738,10566258,10435186,10566258,10074738,9174124,0],[838544,10002490,14169822,14661342,15152862,15021790,15152862,14661342,14169822,14661342,15152862,15021790,15152862,14661342,13760728,9174124,0]],13508141,14169822⟩,⟨32,65536,(-16),(-16),[31,63],[],[[439194,181931,444075,285758,415248,158318,0,262144,515149],[0,253005,515149,356831,99901,229391,71074,333218,75955]],[[328967,281574,19430,0,262144,111015,120501,339708,292315],[47393,0,219207,228693,19175,339708,320278,58134,10741]],[[0],[439194,181931,444075,285758,415248,158318,0,262144,515149],[439194,692199,954343,796025,959224,800907,930397,772412,515149,777293,1030298,871980,615050,744540,595362,848367,591104]],[[0],[328967,281574,19430,0,262144,111015,120501,339708,292315],[376360,328967,548174,557660,510267,668675,649245,601852,339708,601852,582422,521008,679416,659986,612593,350449,303056]],515149,339708⟩,⟨33,81920,(-16),(-16),[32,65],[],[[44683,372363,700043,1683083,2010763,1397056,655360,327680,0],[2010763,1683083,941387,327680,0,327680,655360,1638400,1966080]],[[114595,442275,769955,1455007,1966080,1638400,655360,327680,0],[1966080,1638400,655360,327680,0,327680,838753,1523805,1851485]],[[0],[44683,372363,700043,1683083,2010763,1397056,655360,327680,0],[2055446,2383126,2710806,3693846,4021526,3693846,3080139,2338443,2010763,2338443,3321483,3649163,3976843,3363136,2621440,2293760,1966080]],[[0],[114595,442275,769955,1455007,1966080,1638400,655360,327680,0],[2080675,2408355,2736035,3421087,3932160,3604480,3276800,2293760,1966080,2293760,2978812,3489885,3817565,3489885,2506845,2179165,1851485]],2010763,1966080⟩,⟨34,65536,(-16),(-16),[33,67],[],[[50905,313049,555963,293819,388819,293819,524288,262144,0],[555963,293819,31675,262144,167144,262144,0,242914,505058]],[[178906,441050,555963,293819,377505,291092,553236,262144,0],[555963,264871,2727,264871,178458,262144,0,114913,377057]],[[0],[50905,313049,555963,293819,388819,293819,524288,262144,0],[606868,869012,1111926,849782,944782,849782,1080251,818107,555963,818107,1061021,798877,893877,798877,1029346,767202,505058]],[[0],[178906,441050,555963,293819,377505,291092,553236,262144,0],[734869,997013,1111926,849782,933468,847055,1109199,818107,555963,818107,933020,815380,754562,668149,930293,639201,377057]],555963,555963⟩,⟨35,98304,(-16),(-16),[34,69],[],[[533517,926733,1319949,1713165,1579264,1696659,0,831146,437930],[1275235,882019,409722,16506,133901,0,393216,786432,1179648]],[[209865,603081,996297,1389513,1255080,1373007,786432,393216,0],[1389513,996297,409722,16506,134433,0,393216,786432,1179648]],[[0],[533517,926733,1319949,1713165,1579264,1696659,0,831146,437930],[1808752,2201968,2595184,2988400,2854499,2971894,2578678,2106381,1713165,2106381,2499597,2892813,2758912,2876307,1617578,2010794,1617578]],[[0],[209865,603081,996297,1389513,1255080,1373007,786432,393216,0],[1599378,1992594,2385810,2779026,2644593,2762520,2369304,1782729,1389513,1782729,2175945,2569161,2434728,2552655,1966080,1572864,1179648]],1713165,1389513⟩,⟨37,147456,(-16),(-16),[36,73],[],[[8144751,7554927,8144751,8341359,8406895,8341359,8144751,7554927,0],[1441792,851968,262144,65536,0,65536,262144,851968,262144]],[[419272,7797868,8387692,8584300,8649836,8305266,8387692,7797868,0],[419272,3210348,2620524,2702950,2358380,2423916,2620524,3210348,0]],[[0],[8144751,7554927,8144751,8341359,8406895,8341359,8144751,7554927,0],[9586543,8996719,9586543,9783151,9848687,9783151,9586543,8996719,8406895,8996719,9193327,9258863,9193327,8996719,8406895,7817071,262144]],[[0],[419272,7797868,8387692,8584300,8649836,8305266,8387692,7797868,0],[838544,8217140,11008216,11598040,11794648,11860184,11515614,11598040,11008216,11598040,11794648,11860184,11515614,11598040,11008216,7797868,0]],8406895,11008216⟩,⟨38,73728,(-16),(-16),[37,75],[],[[143405,390500,651202,356290,651202,356290,589824,294912,0],[651202,356290,61378,294912,0,294912,0,260702,507797]],[[144468,439380,654461,359549,651734,356822,589824,294912,0],[654461,359549,64637,297639,2727,294912,0,215081,509993]],[[0],[143405,390500,651202,356290,651202,356290,589824,294912,0],[794607,1041702,1302404,1007492,1302404,1007492,1241026,946114,651202,946114,1158999,911904,1158999,864087,1097621,802709,507797]],[[0],[144468,439380,654461,359549,651734,356822,589824,294912,0],[798929,1093841,1308922,1014010,1306195,1011283,1244285,949373,654461,949373,1164454,884736,1161727,866815,1099817,804905,509993]],651202,654461⟩,⟨39,98304,(-16),(-16),[38,77],[],[[82862,476078,869294,2048942,2359296,1966080,786432,393216,0],[2359296,1966080,786432,393216,0,310354,703570,1883218,2276434]],[[140047,533263,926479,2106127,2359296,1966080,786432,393216,0],[2359296,1966080,786432,393216,0,253169,646385,1826033,2219249]],[[0],[82862,476078,869294,2048942,2359296,1966080,786432,393216,0],[2442158,2835374,3228590,4408238,4718592,4325376,3932160,2752512,2359296,2752512,3932160,4325376,4635730,4242514,3062866,2669650,2276434]],[[0],[140047,533263,926479,2106127,2359296,1966080,786432,393216,0],[2499343,2892559,3285775,4465423,4718592,4325376,3932160,2752512,2359296,2752512,3932160,4325376,4578545,4185329,3005681,2612465,2219249]],2359296,2359296⟩]
set_option maxRecDepth 200000 in
private def h3_f3_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[(0,0)],[],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(0,1),(5,0)],[(6,0)],[(7,0)],[(8,0)],[(1,1),(9,0)],[(10,0)],[(0,2),(2,1),(11,0)],[(12,0)],[],[(14,0)],[(4,1),(15,0)],[(16,0)],[],[(18,0)],[(6,1),(19,0)],[(2,2),(20,0)],[(7,1),(21,0)],[(22,0)],[],[(24,0)],[(1,2),(9,1),(25,0)],[(4,2),(26,0)],[(10,1),(27,0)],[(28,0)],[],[(29,0)],[(12,1),(30,0)],[(6,2),(31,0)],[],[],[(0,3),(7,2),(14,1)],[],[(4,3),(15,1)],[(2,3),(8,1)],[(16,1)],[],[],[],[(3,1),(18,1)],[(10,2)],[(6,3),(19,1)],[],[(0,4),(2,4),(11,1),(20,1)],[(4,4)],[(1,3),(7,3),(21,1)],[(12,2)],[(22,1)],[],[],[],[(24,1)],[(2,5),(14,2)],[(1,4),(9,2),(25,1)],[(6,4)],[(0,5),(4,5),(15,2),(26,1)],[],[(10,3),(27,1)],[(16,2)],[(3,2),(7,4),(28,1)],[],[],[],[(29,1)],[(8,2),(18,2)],[(12,3),(30,1)],[(4,6)],[(0,6),(6,5),(19,2),(31,1)],[],[],[(2,6),(20,2)]]
set_option maxRecDepth 200000 in
private def h3_f3_domL : List (List Nat) := [[22,30,31,32,38,39,40,41,42,48,49,50,58],[21,22,23,29,33,38,42,47,51,57,58,59],[21,22,23,29,33,38,42,47,51,57,58,59],[13,20,24,37,43,56,60,67],[21,22,23,29,33,38,42,47,51,57,58,59],[4,12,13,14,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,66,67,68,76],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[4,12,13,14,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,66,67,68,76],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,61,64,70,74,75,76,77,78],[4,13,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,76],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,18,26,27,36,45,55,61,64,70,74,75,76,77,78],[4,13,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,76],[62],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[54],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,61,65,66,67,68,69,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,55,61,64,70,74,75,76,77,78],[20,21,22,23,24,29,33,36,38,42,43,44,47,51,56,57,58,59,60,76],[79],[20,21,22,23,24,29,33,36,38,42,43,44,47,51,56,57,58,59,60,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,55,61,64,70,74,75,76,77,78],[3,4,5,10,11,15,16,19,25,27,35,36,44,45,53,55,61,64,65,69,70,75,76,77],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[3,4,5,6,10,16,26,27,35,36,44,45,53,55,61,64,70,75,76,77],[72],[13,14,20,21,23,24,29,33,36,37,43,44,47,51,56,57,59,60,67,68,76],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,18,26,27,36,45,55,61,64,70,74,75,76,77,78],[71],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,18,26,27,36,45,61,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,26,27,35,36,44,45,53,55,61,64,65,69,70,74,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,36,45,55,61,64,70,74,75,76,77,78],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[80],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,55,61,64,70,74,75,76,77,78],[4,12,13,14,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,66,67,68,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,55,61,64,70,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,61,63,73,74,75,76,77,78],[4,11,12,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,6,7,16,17,18,26,27,36,45,61,63,73,74,75,76,77,78],[4,11,12,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,76],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,18,26,27,36,45,55,61,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,53,55,61,64,70,74,75,76,77,78],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,6,7,17,18,26,27,35,36,44,45,53,61,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,26,27,35,36,44,45,53,55,61,64,65,69,70,74,75,76,77,78],[4,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,66,67,68,76],[1,2,3,4,5,6,7,17,26,27,35,36,44,45,53,61,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[22,30,31,32,38,39,40,41,42,48,49,50,58],[12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,18,26,27,36,45,55,61,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,36,45,55,61,64,70,74,75,76,77,78],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,6,7,17,18,26,27,35,36,44,45,53,61,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[9],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77]]
private def h3_f3_domMs : List Nat := [290209229724188672,1011203535898935296,1011203535898935296,148798940621870997504,1011203535898935296,76077944011463377580048,2236182634561536000,76077944011463377580048,76075602139657110843408,265450993684133439920144,75707673887732998873104,586774797143715434529916,75707385652683918549008,76556334369347631372304,265082063271091549800504,265082063271091549800504,75707673887732998873104,586774824147686653232252,75707385652683918549008,4611686018427387904,265082063271091549800504,76556334369347631372304,75707673887732998873104,18014398509481984,76703980388464895522832,265451002726551560706104,265082063271091549800504,586774833172512453493884,75560099935005883498496,604462909807314587353088,75560099935005883498496,586774833172512453493884,266281101635882670722104,76556334369347631372304,265653912337376578962552,4722366482869645213696,76002533557863271391232,265082063271091549800504,586774824147686653232252,2361183241434822606848,290209229724188672,595029706091874658681086,290209229724188672,587402022471018578283644,586774824147686653232252,76075602139657110843408,290209229724188672,1208925819614629174706176,2236182634561536000,586774833172512453756028,76077944011463377580048,586774833172512453493884,290209229724188672,595029715116700458942718,76556334378281163347984,595029706091874658746622,76703908330870839769104,517738413742787424272,290209229724188672,1,290209229724188672,517738413742787424272,586774824147686653232252,586774833172512453493884,76556334369347631372304,595029715116700459204862,290209229724188672,587402022471018578283644,76075638168454163918864,595029715116700458942718,290209229724188672,256,290209229724188672,517738413742787424256,586774824147686653232252,586774824147686653232252,76556334369347631372304,595029715116700459204862,290209229724188672,512,265082063271091549800504]
private def h3_f3_rows2 : List Int := [-1504,-864,-630,0,-430,335,-390,362,-799,1814,-4376,3455,-4161,1698,3207,3301,-5025,5082,-4149,23120,3071,1988,-2653,26320,1059,2515,3270,5409,-3293,35300,-3037,4907,3325,1729,4286,46976,-2269,2263,3702,36100,-1504,8077,-1504,4182,5735,-93,-1504,47232,-390,4699,173,4682,-1504,7702,1483,6165,945,-733,-1504,57472,-1504,-477,5948,4909,1722,8230,-1504,3991,803,9386,-1504,55168,-1504,291,6231,4661,1703,8985,-1504,40100,3361]
private def h3_f3_cols2 : List Int := [0,22689,16207,12897,11893,12946,16258,22787,0,0,13955,9148,6600,5842,6600,9151,14131,22812,16211,9148,5152,3330,2800,3330,5152,9151,16305,12906,6600,3330,2152,1828,2152,3330,6600,13045,11943,5842,2800,1828,1504,1828,2800,5846,12061,12906,6600,3330,2152,1828,2152,3330,6600,13032,0,9148,5152,3330,2800,3330,5152,9183,0,22730,14127,9148,6600,5846,6608,9183,14164,0,0,22705,16289,12916,11954,12942,16339,0,0]
set_option maxRecDepth 200000 in
private def h3_f3_bands2 : List BandAny := [.b0 20 8 (-4) 0 [19,39,59,79],.b0 24 8 4 8 [23,47,71],.b0 30 8 0 (-2) [29,59],.b0 36 12 0 0 [35,71],.b0 40 16 0 0 [39,79],.b1 6 2 (-44) (-58) [5,11,17,41,53,65,77] [59,71,35,29,47,23] [[61,515,468,515,469,515,451,515,0],[573,592,555,619,495,504,0,176,65],[185,165,185,83,0,201,201,210,228],[1069,1078,1077,1077,800,1085,0,1112,1121],[1273,1273,1117,1273,1281,1285,0,1317,1316],[8,8,0,0,8,19,27,51,51],[32,32,8,0,8,32,51,75,75]] [[118,591,495,591,575,591,495,591,0],[0,278,325,631,719,838,787,870,885],[3,0,16,9,15,8,23,31,44],[0,8,8,8,7,8,16,28,36],[1,1,1,0,1,9,17,29,29],[8,8,0,0,8,16,24,36,36],[32,32,8,0,8,16,36,60,60]] [[0],[61,515,468,515,469,515,451,515,0],[634,1088,1107,1088,1134,1088,1134,1088,1134,1070,1134,1010,1019,627,691,580,65],[819,1273,1292,1273,1319,1299,1319,1308,1319,1335,1335,1344,1362,1344,1362,1344,1362,1344,1362,1238,1247,901,919,808,293],[1888,2342,2361,2370,2388,2397,2396,2397,2396,2404,2413,2431,2440,2440,2440,2440,2447,2456,2456,2474,2483,2474,2483,2474,2483,2474,2483,2359,2368,2031,2040,1929,1414],[3161,3615,3634,3643,3661,3670,3670,3670,3670,3678,3687,3705,3714,3713,3714,3713,3721,3730,3748,3757,3757,3757,3757,3764,3773,3773,3791,3800,3799,3800,3799,3800,3799,3800,3799,3685,3684,3357,3356,3245,2730],[3169,3623,3642,3651,3669,3678,3678,3678,3678,3686,3695,3713,3722,3722,3722,3722,3729,3738,3756,3765,3765,3765,3765,3772,3781,3799,3808,3808,3808,3808,3815,3824,3824,3842,3851,3851,3851,3851,3851,3851,3851,3851,3850,3736,3735,3408,3407,3296,2781],[3201,3655,3674,3683,3701,3710,3710,3710,3710,3718,3727,3745,3754,3754,3754,3754,3761,3770,3788,3797,3797,3797,3797,3804,3813,3831,3840,3840,3840,3840,3847,3856,3874,3883,3883,3883,3883,3890,3899,3899,3917,3926,3926,3926,3926,3926,3926,3926,3926,3926,3925,3811,3810,3483,3482,3371,2856]] [[0],[118,591,495,591,575,591,495,591,0],[118,591,869,916,1222,1310,1429,1378,1461,1476,1461,1476,1461,1476,1461,1476,885],[121,594,872,919,1225,1313,1432,1429,1464,1479,1477,1492,1485,1492,1485,1499,1507,1520,1507,1520,1507,1520,1507,1520,929],[121,594,872,919,1225,1313,1432,1440,1464,1479,1487,1492,1500,1500,1500,1500,1507,1520,1528,1528,1528,1528,1528,1536,1548,1556,1548,1556,1548,1556,1548,1556,965],[122,595,873,920,1226,1314,1433,1441,1465,1480,1488,1493,1501,1501,1501,1501,1508,1521,1529,1529,1529,1529,1529,1537,1549,1557,1557,1557,1557,1557,1565,1577,1585,1585,1585,1585,1585,1585,1585,1585,994],[130,603,881,928,1234,1322,1441,1449,1473,1488,1496,1501,1509,1509,1509,1509,1516,1529,1537,1537,1537,1537,1537,1545,1557,1565,1565,1565,1565,1565,1573,1585,1593,1593,1593,1593,1593,1601,1613,1621,1621,1621,1621,1621,1621,1621,1621,1621,1030],[162,635,913,960,1266,1354,1473,1481,1505,1520,1528,1533,1541,1541,1541,1541,1548,1561,1569,1569,1569,1569,1569,1577,1589,1597,1597,1597,1597,1597,1605,1617,1625,1625,1625,1625,1625,1633,1645,1653,1653,1653,1653,1653,1661,1673,1681,1681,1681,1681,1681,1681,1681,1681,1681,1681,1090]] 3797 1597,.b1 7 6 (-88) (-88) [6,13,20,27,34,41,48,55,62,69,76] [] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0,.b1 8 4 (-36) (-32) [7,15,31,55,63] [71,79,39,47,23] [[61,484,351,487,441,487,351,484,0],[19,3,19,3,19,3,19,0,19],[0,16,0,16,0,16,0,16,0],[209,0,209,193,209,193,209,193,209],[0,16,0,16,0,16,0,16,0]] [[119,592,584,595,549,595,568,592,0],[4,0,7,9,20,12,24,30,27],[0,7,3,15,16,23,20,36,33],[450,417,463,459,466,0,479,476,482],[0,7,3,15,7,23,20,36,32]] [[0],[61,484,351,487,441,487,351,484,0],[80,503,487,506,490,506,490,506,490,506,490,506,487,506,484,503,19],[80,503,519,506,522,506,522,506,522,506,522,506,522,506,522,506,522,506,522,506,522,506,519,503,19],[289,712,728,715,731,715,731,715,731,715,731,715,731,715,731,715,731,715,731,715,731,715,731,715,731,715,731,715,731,715,728,712,228],[289,712,728,744,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,747,731,744,728,712,228]] [[0],[119,592,584,595,549,595,568,592,0],[123,596,592,599,601,612,604,616,622,619,625,622,625,622,622,619,27],[123,596,603,599,611,612,619,616,632,629,635,637,648,645,652,658,655,661,658,661,658,658,655,652,60],[573,1046,1053,1059,1066,1062,1074,1075,1082,1079,1095,1092,1098,1100,1111,1108,1115,1121,1127,1124,1131,1137,1134,1140,1137,1143,1140,1143,1140,1140,1137,1134,542],[573,1046,1053,1060,1066,1073,1074,1081,1082,1089,1095,1102,1099,1110,1111,1118,1115,1131,1128,1134,1136,1147,1144,1151,1157,1163,1160,1167,1173,1170,1176,1173,1179,1176,1179,1176,1176,1173,1170,1166,574]] 731 1115,.b1 9 6 (-56) (-56) [8,17,26,44,53,62,80] [71,35] [[61,824,803,836,834,836,803,816,0],[97,71,76,51,33,31,13,0,13],[97,73,76,52,55,31,33,0,13],[319,232,298,140,0,140,256,232,235],[190,166,169,145,0,124,127,103,106],[91,67,69,45,48,24,0,3,6],[90,66,69,45,48,24,0,3,6]] [[118,927,892,943,941,935,892,923,0],[70,61,58,49,43,25,33,0,21],[149,143,108,131,125,119,0,79,100],[104,98,92,86,80,0,68,34,56],[110,104,98,92,86,0,43,67,61],[61,37,48,42,36,30,24,0,12],[73,49,61,55,49,43,19,0,24]] [[0],[61,824,803,836,834,836,803,816,0],[158,921,900,933,931,933,910,913,887,892,867,849,847,849,816,829,13],[255,1018,997,1030,1028,1030,1007,1010,986,989,965,968,944,947,923,926,902,905,881,884,860,862,829,842,26],[574,1337,1316,1349,1347,1349,1326,1329,1305,1308,1284,1287,1263,1266,1242,1245,1221,1224,1200,1203,1179,1182,1158,1161,1137,1140,1116,1119,1095,1098,1074,1077,261],[764,1527,1506,1539,1537,1539,1516,1519,1495,1498,1474,1477,1453,1456,1432,1435,1411,1414,1390,1393,1369,1372,1348,1351,1327,1330,1306,1309,1285,1288,1264,1267,1243,1246,1222,1225,1201,1204,1180,1183,367],[855,1618,1597,1630,1628,1630,1607,1610,1586,1589,1565,1568,1544,1547,1523,1526,1502,1505,1481,1484,1460,1463,1439,1442,1418,1421,1397,1400,1376,1379,1355,1358,1334,1337,1313,1316,1292,1295,1271,1274,1250,1252,1228,1231,1207,1210,1186,1189,373],[945,1708,1687,1720,1718,1720,1697,1700,1676,1679,1655,1658,1634,1637,1613,1616,1592,1595,1571,1574,1550,1553,1529,1532,1508,1511,1487,1490,1466,1469,1445,1448,1424,1427,1403,1406,1382,1385,1361,1364,1340,1343,1319,1322,1298,1301,1277,1280,1256,1258,1234,1237,1213,1216,1192,1195,379]] [[0],[118,927,892,943,941,935,892,923,0],[188,997,988,1013,1011,1005,999,993,984,981,974,968,962,956,923,944,21],[337,1146,1140,1162,1160,1154,1148,1142,1136,1130,1124,1118,1112,1106,1100,1093,1087,1081,1075,1069,1063,1056,1023,1044,121],[441,1250,1244,1266,1264,1258,1252,1246,1240,1234,1228,1222,1216,1210,1204,1198,1192,1186,1180,1174,1168,1162,1156,1149,1143,1137,1131,1125,1119,1112,1079,1100,177],[551,1360,1354,1376,1374,1368,1362,1356,1350,1344,1338,1332,1326,1320,1314,1308,1302,1296,1290,1284,1278,1272,1266,1260,1254,1248,1242,1235,1229,1223,1217,1211,1205,1198,1192,1186,1180,1173,1167,1161,238],[612,1421,1415,1437,1435,1429,1423,1417,1411,1405,1399,1393,1387,1381,1375,1369,1363,1357,1351,1345,1339,1333,1327,1321,1315,1309,1303,1296,1290,1284,1278,1272,1266,1260,1254,1247,1241,1235,1229,1223,1217,1210,1204,1198,1192,1185,1179,1173,250],[685,1494,1488,1510,1508,1502,1496,1490,1484,1478,1472,1466,1460,1454,1448,1442,1436,1430,1424,1418,1412,1406,1400,1394,1388,1382,1376,1370,1364,1358,1352,1346,1339,1333,1327,1321,1315,1309,1303,1297,1290,1284,1278,1272,1266,1260,1253,1247,1241,1235,1228,1222,1216,1209,1203,1197,274]] 1466 1364,.b1 11 10 (-56) (-56) [10,21,32,43,54,65,76] [] [[62,1885,1980,1980,1980,1980,1980,1881,0],[0,95,95,95,95,95,95,95,30],[63,97,97,76,0,97,95,97,97],[172,172,0,136,145,172,172,172,172],[61,219,219,190,216,190,219,219,0],[40,40,40,3,3,0,0,40,37],[61,161,161,108,124,108,161,161,0]] [[118,1995,2087,2087,2086,2087,2087,1990,0],[9,101,100,98,97,97,98,97,0],[59,59,57,57,49,56,55,55,0],[40,39,39,38,6,37,36,0,35],[118,330,330,298,323,298,327,327,0],[42,41,41,1,0,0,33,38,37],[119,273,273,217,232,230,270,270,0]] [[0],[62,1885,1980,1980,1980,1980,1980,1881,0],[62,1885,1980,2075,2075,2075,2075,2075,2075,2075,2075,2075,2075,2075,2010,1911,30],[125,1948,2043,2138,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2172,2107,2008,127],[297,2120,2215,2310,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2344,2279,2180,299],[358,2181,2339,2434,2529,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2563,2498,2399,2180,299],[398,2221,2379,2474,2569,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2603,2600,2535,2436,2217,336],[459,2282,2440,2540,2635,2730,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2764,2761,2696,2597,2436,2217,336]] [[0],[118,1995,2087,2087,2086,2087,2087,1990,0],[127,2004,2096,2188,2188,2187,2188,2188,2187,2185,2184,2185,2185,2184,2087,1990,0],[186,2063,2155,2247,2247,2247,2247,2247,2247,2246,2245,2244,2244,2244,2243,2242,2241,2241,2240,2240,2239,2184,2087,1990,0],[226,2103,2195,2287,2287,2287,2287,2287,2287,2286,2286,2285,2284,2284,2283,2283,2282,2281,2281,2280,2279,2279,2278,2277,2277,2276,2275,2275,2274,2219,2122,2025,35],[344,2221,2433,2525,2617,2617,2617,2617,2617,2617,2617,2616,2616,2615,2614,2614,2613,2613,2612,2611,2611,2610,2610,2609,2608,2608,2607,2606,2606,2605,2604,2604,2603,2602,2602,2601,2546,2449,2352,2025,35],[386,2263,2475,2567,2659,2659,2659,2659,2659,2659,2659,2658,2658,2657,2657,2656,2655,2655,2654,2654,2653,2652,2652,2651,2651,2650,2649,2649,2648,2648,2647,2646,2646,2645,2644,2644,2643,2642,2642,2641,2640,2640,2639,2638,2583,2486,2389,2062,72],[505,2382,2594,2748,2840,2932,2932,2932,2932,2932,2932,2932,2932,2931,2931,2930,2930,2929,2928,2928,2927,2927,2926,2925,2925,2924,2924,2923,2922,2922,2921,2921,2920,2919,2919,2918,2918,2917,2916,2916,2915,2914,2914,2913,2912,2912,2911,2910,2910,2909,2908,2853,2756,2659,2389,2062,72]] 2764 2922,.b1 12 4 (-4) (-16) [11] [59,71,35,47,23] [[64,16,0,16,64,144,256,400,576]] [[1024,784,576,400,256,144,64,16,0]] [[0],[64,16,0,16,64,144,256,400,576]] [[0],[1024,784,576,400,256,144,64,16,0]] 0 0,.b1 13 12 (-48) (-48) [12,25,38,51,64,77] [] [[61,1828,1892,1878,1892,1878,1892,1824,0],[0,0,0,0,0,0,0,0,0],[264,264,264,0,38,192,241,264,264],[81,81,0,81,81,81,81,81,81],[61,153,153,105,105,100,153,153,0],[48,48,0,0,40,48,0,48,40]] [[118,1935,2013,1999,1999,1999,2013,1931,0],[16,16,16,2,15,0,14,13,13],[123,137,16,123,58,121,48,134,0],[47,10,0,45,44,44,43,43,42],[118,261,261,213,212,205,258,258,0],[98,97,49,1,0,48,47,94,93]] [[0],[61,1828,1892,1878,1892,1878,1892,1824,0],[61,1828,1892,1892,1892,1892,1892,1892,1892,1892,1892,1892,1892,1892,1892,1824,0],[325,2092,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2156,2088,264],[406,2173,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2237,2169,345],[467,2234,2326,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2390,2322,2169,345],[515,2282,2374,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2438,2430,2362,2209,385]] [[0],[118,1935,2013,1999,1999,1999,2013,1931,0],[134,1951,2029,2029,2029,2015,2029,2029,2029,2026,2028,2013,2027,2026,2026,1944,13],[257,2074,2152,2166,2166,2166,2152,2166,2166,2166,2163,2165,2150,2164,2163,2163,2160,2162,2147,2161,2160,2160,2078,1944,13],[304,2121,2199,2213,2213,2213,2211,2213,2213,2213,2211,2212,2211,2211,2210,2210,2209,2209,2208,2208,2207,2207,2206,2205,2205,2204,2204,2203,2203,2202,2120,1986,55],[422,2239,2382,2460,2474,2474,2474,2474,2474,2474,2474,2474,2473,2473,2472,2472,2471,2471,2470,2470,2469,2469,2468,2468,2467,2466,2466,2465,2465,2464,2464,2463,2462,2462,2461,2461,2460,2378,2244,1986,55],[520,2337,2480,2558,2572,2572,2572,2572,2572,2572,2572,2572,2571,2571,2570,2570,2569,2569,2568,2568,2567,2567,2566,2566,2565,2564,2564,2563,2563,2562,2562,2561,2560,2560,2559,2559,2558,2558,2557,2556,2556,2555,2555,2554,2553,2471,2337,2079,148]] 2438 2565,.b1 14 6 (-40) (-40) [13,27,41,55,69] [] [[61,202,178,125,130,125,155,169,0],[116,54,68,44,0,4,5,20,44],[117,93,69,45,0,5,6,21,45],[1729,1705,1681,1198,813,1185,0,1632,1656],[136,112,48,24,0,24,38,62,64]] [[119,285,269,214,237,205,235,258,0],[67,51,50,35,20,33,56,0,24],[27,50,33,17,16,1,0,23,22],[817,802,801,310,0,767,791,637,774],[52,75,51,27,3,0,24,48,48]] [[0],[61,202,178,125,130,125,155,169,0],[177,318,294,270,246,241,271,285,223,246,222,169,174,175,199,213,44],[294,435,411,387,363,358,388,402,378,363,339,315,291,292,316,330,306,291,267,214,219,220,244,258,89],[2023,2164,2140,2116,2092,2087,2117,2131,2107,2092,2068,2044,2020,2021,2045,2059,2035,2020,1996,1972,1948,1949,1973,1987,1963,1947,1923,1870,1875,1876,1900,1914,1745],[2159,2300,2276,2252,2228,2223,2253,2267,2243,2228,2204,2180,2156,2179,2193,2195,2171,2156,2132,2108,2084,2107,2121,2123,2099,2084,2060,2036,2012,2035,2049,2051,2027,2011,1987,1937,1939,1962,1976,1978,1809]] [[0],[119,285,269,214,237,205,235,258,0],[186,352,336,335,320,305,318,341,325,309,293,278,291,314,259,282,24],[213,379,402,386,385,370,355,368,391,375,359,357,342,341,364,363,347,331,315,314,337,336,305,304,46],[1030,1196,1219,1204,1203,1187,1186,1185,1208,1193,1192,1176,1160,1159,1182,1180,1165,1164,1148,1132,1155,1154,1138,1137,1121,1105,1128,1127,1111,1110,1079,1078,820],[1082,1248,1271,1294,1279,1278,1262,1261,1260,1283,1268,1267,1251,1235,1234,1257,1256,1241,1240,1224,1208,1230,1230,1228,1213,1212,1196,1203,1203,1202,1186,1185,1169,1176,1176,1175,1159,1158,1127,1126,868]] 2084 1208,.b1 17 16 (-32) (-32) [16,33,50,67] [] [[61,2052,2244,2244,2244,2244,2244,2048,0],[2,98,87,98,98,98,98,98,0],[61,540,540,540,502,540,540,540,0],[223,223,0,223,159,223,159,159,223]] [[118,2159,2351,2351,2351,2351,2351,2155,0],[0,154,154,154,191,191,191,191,0],[118,647,503,647,609,647,503,647,0],[0,0,0,0,0,0,0,0,0]] [[0],[61,2052,2244,2244,2244,2244,2244,2048,0],[63,2054,2246,2342,2342,2342,2342,2342,2342,2342,2342,2342,2342,2342,2244,2048,0],[124,2115,2594,2786,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2784,2588,2048,0],[347,2338,2817,3009,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3105,3007,2811,2271,223]] [[0],[118,2159,2351,2351,2351,2351,2351,2155,0],[118,2159,2351,2505,2505,2505,2542,2542,2542,2542,2542,2542,2542,2542,2351,2155,0],[236,2277,2806,2998,3152,3152,3152,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,2998,2802,2155,0],[236,2277,2806,2998,3152,3152,3152,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,3189,2998,2802,2155,0]] 3105 3189,.b1 19 18 (-32) (-32) [18,37,56,75] [] [[61,1828,1898,1884,1880,1884,1898,1824,0],[90,68,72,0,72,68,72,86,64],[62,321,249,313,243,313,249,313,0],[157,171,149,118,0,118,81,153,167]] [[118,1935,1995,1981,1987,1981,1995,1931,0],[0,89,149,188,217,215,209,223,209],[118,423,359,423,349,415,348,423,0],[58,72,0,64,58,64,29,64,66]] [[0],[61,1828,1898,1884,1880,1884,1898,1824,0],[151,1918,1988,1974,1970,1974,1988,1966,1970,1984,1970,1966,1970,1984,1962,1888,64],[213,1980,2239,2309,2295,2301,2295,2309,2287,2301,2305,2301,2297,2301,2305,2283,2297,2283,2297,2283,2297,2275,2201,1888,64],[370,2137,2396,2466,2480,2466,2472,2466,2480,2458,2472,2476,2472,2468,2472,2476,2454,2468,2472,2468,2464,2468,2472,2450,2464,2450,2464,2450,2464,2442,2368,2055,231]] [[0],[118,1935,1995,1981,1987,1981,1995,1931,0],[118,1935,2024,2084,2144,2183,2212,2210,2204,2218,2212,2210,2204,2218,2204,2140,209],[236,2053,2358,2447,2507,2567,2606,2635,2633,2635,2641,2635,2641,2635,2641,2627,2641,2635,2633,2627,2641,2627,2563,2140,209],[294,2111,2416,2505,2565,2625,2664,2693,2707,2705,2707,2713,2707,2713,2707,2713,2699,2713,2707,2705,2707,2713,2707,2705,2707,2705,2699,2705,2707,2693,2629,2206,275]] 2454 2699,.b2 18 6 0 0 779 17 53 [71,35] [(2,677),(3,655),(4,542),(5,630),(6,643),(10,755),(16,608),(18,695),(26,608),(27,779),(36,727),(45,681),(55,5),(61,0),(64,609),(70,603),(74,637),(75,677),(76,522),(77,675),(78,603)] [(1,200),(2,128),(3,104),(4,126),(5,102),(6,126),(7,166),(17,194),(26,122),(27,296),(35,76),(36,267),(44,24),(45,195),(53,0),(61,48),(63,195),(73,160),(74,136),(75,149),(76,148),(77,59),(78,72)],.b2 28 12 0 0 741 27 55 [] [(2,698),(3,651),(4,547),(5,604),(6,642),(10,764),(16,642),(26,675),(27,684),(35,587),(36,567),(44,491),(45,724),(53,640),(55,0),(61,15),(64,625),(70,640),(74,689),(75,704),(76,558),(77,681),(78,633)] [(1,91),(2,108),(3,60),(4,84),(5,13),(6,52),(7,100),(16,0),(17,163),(18,149),(26,65),(27,101),(36,149),(45,114),(61,24),(63,114),(73,147),(74,99),(75,113),(76,95),(77,89),(78,43)],.b2 29 28 0 0 3836 28 57 [] [(20,2525),(21,2703),(22,2685),(23,2703),(24,2525),(29,2703),(33,2703),(36,118),(38,2685),(42,2685),(43,2379),(44,0),(47,2703),(51,2703),(56,2525),(57,2703),(58,2685),(59,2703),(60,2525),(76,107)] [(4,168),(12,1213),(13,1263),(14,1213),(20,1245),(24,1245),(28,1213),(34,1213),(36,118),(37,1263),(43,1259),(44,0),(46,1213),(52,1213),(56,1245),(60,1245),(66,1213),(67,1259),(68,1205)],.b2 31 30 0 0 3524 30 61 [] [(20,2397),(21,2527),(22,2493),(23,2527),(24,2397),(29,2527),(33,2527),(36,118),(38,2493),(42,2493),(43,2267),(44,0),(47,2527),(51,2527),(56,2397),(57,2527),(58,2493),(59,2527),(60,2397),(76,107)] [(4,168),(12,1117),(13,1151),(14,1117),(20,1117),(24,1117),(28,1117),(34,1117),(36,118),(37,1151),(43,1147),(44,0),(46,1117),(52,1117),(56,1117),(60,1117),(66,1117),(67,1147),(68,1109)],.b2 32 16 0 0 119 31 63 [] [(2,87),(3,66),(4,51),(5,54),(6,118),(10,113),(16,70),(26,79),(27,72),(35,15),(36,51),(44,0),(45,105),(53,48),(55,87),(61,71),(64,23),(70,7),(74,2),(75,66),(76,9),(77,54),(78,38)] [(2,80),(3,64),(4,109),(5,52),(6,116),(10,111),(16,95),(26,77),(27,70),(35,13),(36,119),(44,67),(45,103),(53,46),(55,103),(61,69),(64,48),(70,5),(74,0),(75,64),(76,67),(77,52),(78,31)],.b2 33 20 0 0 354 32 65 [] [(3,318),(4,350),(5,270),(10,215),(11,113),(15,112),(16,32),(19,135),(25,112),(27,295),(35,214),(36,354),(44,294),(45,274),(53,206),(55,114),(61,82),(64,33),(65,113),(69,80),(70,0),(75,265),(76,255),(77,240)] [(1,434),(2,194),(3,114),(4,99),(5,89),(6,169),(7,401),(17,400),(18,228),(26,160),(27,140),(35,80),(36,60),(44,0),(45,140),(53,59),(61,219),(63,402),(73,402),(74,164),(75,84),(76,4),(77,36),(78,116)],.b2 34 16 0 0 356 33 67 [] [(4,74),(11,155),(12,100),(14,63),(15,116),(19,167),(25,127),(28,100),(34,63),(36,119),(44,0),(46,100),(52,63),(55,156),(61,84),(65,155),(66,104),(68,55),(69,84),(76,14)] [(2,139),(3,365),(4,342),(5,316),(6,89),(10,336),(11,2),(15,0),(16,159),(26,264),(27,357),(35,217),(36,356),(44,237),(45,357),(53,230),(55,67),(61,32),(64,227),(65,66),(69,32),(70,191),(74,58),(75,346),(76,282),(77,320),(78,8)],.b2 35 24 0 0 429 34 69 [] [(3,429),(4,397),(5,380),(6,177),(10,408),(16,231),(26,129),(27,421),(35,281),(36,348),(44,229),(45,421),(53,294),(55,35),(61,0),(64,235),(70,199),(75,410),(76,336),(77,384)] [(1,326),(2,141),(3,45),(4,93),(5,19),(6,115),(7,290),(17,290),(26,104),(27,135),(35,8),(36,200),(44,81),(45,148),(53,8),(61,117),(63,294),(73,294),(74,145),(75,49),(76,32),(77,0),(78,96)],.b2 37 36 0 0 2746 36 73 [] [(13,1935),(14,1789),(20,2013),(21,1999),(23,1999),(24,2013),(29,1999),(33,1999),(36,118),(37,1935),(43,1931),(44,0),(47,1999),(51,1999),(56,2013),(57,1999),(59,1999),(60,2013),(67,1931),(68,1781),(76,107)] [(12,829),(13,815),(14,829),(20,733),(24,733),(28,829),(34,829),(36,118),(37,815),(43,811),(44,0),(46,829),(52,829),(56,733),(60,733),(66,829),(67,811),(68,821)],.b2 38 18 0 0 606 37 75 [] [(3,134),(4,194),(5,59),(11,280),(15,218),(19,337),(25,199),(27,404),(35,55),(36,379),(44,51),(45,337),(53,0),(55,337),(61,168),(65,262),(69,168),(75,142),(76,158),(77,93)] [(2,495),(3,513),(4,448),(5,464),(6,416),(10,510),(16,341),(18,442),(26,341),(27,551),(36,555),(45,551),(55,27),(61,0),(64,356),(70,327),(74,404),(75,484),(76,376),(77,459),(78,325)],.b2 39 24 0 0 610 38 77 [] [(2,211),(3,354),(4,403),(5,307),(6,129),(10,302),(16,129),(18,100),(26,129),(27,610),(36,514),(45,418),(55,33),(61,0),(64,130),(70,96),(74,130),(75,335),(76,342),(77,311),(78,47)] [(1,610),(2,395),(3,299),(4,268),(5,275),(6,371),(7,576),(17,576),(18,706),(26,288),(27,802),(35,192),(36,865),(44,96),(45,577),(53,0),(61,192),(63,577),(73,577),(74,399),(75,303),(76,207),(77,256),(78,352)],.b3 10 4 4 6 4375 9 49 69 [59,79,29,39,19] [(4,181),(11,322),(12,266),(14,269),(15,319),(19,322),(25,319),(28,266),(34,269),(36,131),(44,13),(46,266),(52,266),(55,322),(61,287),(65,322),(66,266),(68,258),(69,288),(75,26),(76,120),(77,0)] [(2,494),(3,511),(4,472),(5,508),(6,491),(10,495),(16,491),(18,559),(26,492),(27,599),(35,508),(36,469),(44,489),(45,615),(53,558),(55,0),(61,523),(64,495),(70,579),(74,582),(75,599),(76,567),(77,597),(78,580)] [(1,3488),(2,2959),(3,2057),(4,1594),(5,2061),(6,2962),(7,3454),(17,3453),(26,2990),(27,2047),(35,2038),(36,1524),(44,1528),(45,2034),(53,2051),(61,0),(63,3576),(73,3576),(74,2946),(75,2107),(76,1666),(77,2157),(78,2972)] [[-1,-1,-1,-1,-1,-1,675,692,-1,689,672,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,816,833,794,830,813,830,791,827,810,-1,-1,-1,-1],[-1,-1,-1,817,833,794,830,814,-1,813,830,791,827,810,-1,-1,-1],[-1,-1,881,825,780,828,878,757,814,763,814,758,777,761,811,-1,-1],[-1,881,921,865,650,868,918,878,764,814,830,774,670,777,827,811,-1],[-1,921,791,760,796,738,788,918,-1,830,811,755,774,758,808,827,-1],[690,865,937,881,833,884,934,868,761,811,880,824,795,827,877,808,505],[730,937,817,322,816,833,794,934,813,880,789,796,792,842,778,877,521],[-1,881,322,817,761,520,764,884,845,901,845,491,848,898,842,827,-1],[746,921,881,825,904,921,889,919,902,918,886,916,899,750,898,795,571],[-1,881,921,904,921,889,919,902,845,901,918,886,916,899,848,824,-1],[-1,937,791,848,865,833,863,902,789,880,868,836,866,849,789,845,-1],[-1,-1,937,881,698,873,903,-1,845,-1,880,824,609,816,846,-1,-1],[-1,-1,817,848,865,833,863,846,901,848,865,833,863,846,866,-1,-1],[-1,-1,-1,904,921,889,919,902,-1,901,886,854,884,867,-1,-1,-1],[-1,-1,-1,-1,904,921,889,919,902,887,855,885,868,-1,-1,-1,-1],[-1,-1,-1,-1,-1,608,702,719,623,717,700,580,-1,-1,-1,-1,-1]],.b3 15 8 0 (-2) 2353 14 44 74 [59,29] [(3,148),(4,196),(5,100),(11,73),(15,70),(19,73),(25,70),(27,139),(35,0),(36,146),(44,28),(45,139),(53,13),(55,73),(61,38),(65,73),(69,39),(75,129),(76,135),(77,103)] [(2,1088),(3,888),(4,726),(5,925),(6,1062),(10,1077),(16,964),(18,1093),(26,1047),(27,1041),(36,971),(45,1041),(55,0),(61,29),(64,905),(70,933),(74,1091),(75,954),(76,749),(77,1016),(78,1065)] [(2,1243),(3,952),(4,841),(5,903),(6,1173),(10,1089),(16,980),(18,1202),(26,1156),(27,999),(36,782),(45,1026),(55,0),(61,19),(64,1040),(70,1003),(74,1269),(75,1106),(76,952),(77,1080),(78,1176)] [[-1,-1,-1,-1,-1,1236,1284,1188,1073,1210,1258,1162,-1,-1,-1,-1,-1],[-1,-1,-1,-1,1225,1273,1177,998,1158,958,1112,1160,1132,-1,-1,-1,-1],[-1,-1,-1,1241,1289,1193,998,1147,-1,1158,958,1195,1243,1147,-1,-1,-1],[-1,-1,1227,1189,1237,1141,1201,-1,1147,-1,1120,888,726,925,1117,-1,-1],[-1,1216,1234,1119,1167,1071,1208,1163,-1,1120,1116,916,754,953,1090,1117,-1],[1232,1223,1227,1189,1237,1141,1201,1111,1186,1105,1101,901,739,938,1075,992,1047],[1239,1216,1114,1161,961,799,1111,1135,1193,1126,926,764,963,1100,-1,977,1075],[1232,1114,1150,73,1161,1101,1005,1111,1186,927,1081,1129,1101,99,1002,-1,1060],[1180,1166,73,1150,-1,1239,1287,1191,1164,1213,1261,1165,-1,1003,99,1085,-1],[1187,1114,1166,-1,1206,1212,1180,1089,1161,1024,1120,1099,1135,-1,1086,29,-1],[-1,1044,1114,1222,1228,1196,1089,1138,1054,1161,1024,1176,1182,1150,-1,933,-1],[-1,1114,1230,1170,1176,1155,1204,1079,-1,933,1091,954,749,1016,1065,961,-1],[-1,1044,1237,1100,1106,1162,1211,1072,102,918,1119,982,777,1044,1093,946,-1],[-1,-1,1230,1170,1176,1155,1204,39,1006,102,1104,967,762,1029,1078,-1,-1],[-1,-1,-1,1164,1027,822,1089,1138,-1,1129,992,787,1054,1103,-1,-1,-1],[-1,-1,-1,-1,1164,1040,1008,1089,1138,993,1062,1068,1104,-1,-1,-1,-1],[-1,-1,-1,-1,-1,1220,1226,1194,1145,1194,1200,1168,-1,-1,-1,-1,-1]],.b3 16 8 2 0 1320 15 31 63 [79,47] [(3,162),(4,191),(5,110),(11,73),(15,54),(19,64),(25,31),(27,175),(35,12),(36,157),(44,16),(45,175),(53,25),(55,64),(61,0),(65,76),(69,25),(75,143),(76,130),(77,114)] [(2,636),(3,680),(4,605),(5,634),(6,538),(10,659),(16,497),(26,517),(27,664),(35,549),(36,571),(44,472),(45,631),(53,528),(55,48),(61,0),(64,577),(70,527),(74,640),(75,660),(76,586),(77,638),(78,537)] [(2,641),(3,680),(4,555),(5,634),(6,538),(10,660),(16,470),(26,517),(27,665),(35,549),(36,503),(44,403),(45,632),(53,529),(55,31),(61,0),(64,550),(70,528),(74,640),(75,661),(76,536),(77,638),(78,542)] [[-1,-1,-1,-1,-1,798,827,871,796,825,729,648,-1,-1,-1,-1,-1],[-1,-1,-1,-1,821,850,769,707,690,734,659,688,607,-1,-1,-1,-1],[-1,-1,-1,732,744,669,698,713,-1,667,711,679,708,627,-1,-1,-1],[-1,-1,811,855,855,809,713,-1,690,-1,648,711,740,659,571,-1,-1],[-1,834,793,837,762,791,718,672,-1,671,652,696,663,650,603,548,-1],[-1,816,811,855,822,809,713,695,692,675,661,705,719,659,563,580,529],[-1,834,704,700,744,669,698,672,724,684,680,605,634,538,582,522,533],[821,695,723,121,739,768,687,710,706,705,689,718,637,54,497,559,565],[839,-1,112,735,-1,802,831,851,800,829,748,652,-1,581,31,517,574],[788,728,641,-1,802,789,773,711,694,714,640,692,611,-1,558,549,544],[-1,752,740,704,724,650,702,702,703,671,691,660,669,631,574,539,-1],[-1,734,815,835,794,813,712,684,-1,593,652,692,679,663,549,543,-1],[-1,752,797,817,743,795,694,702,64,602,656,676,602,654,553,552,-1],[-1,-1,815,835,761,813,712,73,591,76,665,685,658,663,562,-1,-1],[-1,-1,-1,704,724,650,702,602,-1,640,660,586,638,552,-1,-1,-1],[-1,-1,-1,-1,720,736,691,714,665,685,670,663,641,-1,-1,-1,-1],[-1,-1,-1,-1,-1,783,770,790,781,768,667,651,-1,-1,-1,-1,-1]],.b3 21 12 0 0 2270 20 41 62 [] [(3,148),(4,204),(5,99),(11,105),(15,102),(19,105),(25,102),(27,139),(35,0),(36,154),(44,36),(45,139),(53,13),(55,105),(61,70),(65,105),(69,70),(75,129),(76,143),(77,103)] [(1,1291),(2,1131),(3,460),(4,134),(5,427),(6,1105),(7,1200),(17,1182),(18,1180),(26,1054),(27,514),(36,466),(45,546),(61,0),(63,1335),(73,1295),(74,1069),(75,461),(76,92),(77,451),(78,1044)] [(2,986),(3,810),(4,657),(5,774),(6,961),(10,947),(16,807),(18,992),(26,946),(27,829),(36,625),(45,850),(55,0),(61,1),(64,838),(70,838),(74,989),(75,876),(76,680),(77,862),(78,964)] [[-1,-1,-1,-1,1439,1495,1390,1230,575,1253,1348,1404,1299,-1,-1,-1,-1],[-1,-1,-1,1396,1236,565,239,1393,1233,1305,236,1330,1386,1302,-1,-1,-1],[-1,-1,1396,1328,1384,1279,532,1210,1393,1233,1287,1202,1258,1207,1302,-1,-1],[-1,1430,1285,662,718,613,1282,1339,-1,1291,1159,460,134,427,1156,1284,-1],[-1,1445,1285,614,670,581,1259,1354,1321,1327,1167,496,170,463,1141,1236,1182],[1319,1430,1270,694,750,645,1244,1339,1336,1304,1144,473,147,440,1118,1213,1218],[1334,571,1396,1236,565,239,648,1210,1361,1201,530,204,497,1175,1270,-1,1195],[1319,651,-1,1483,1539,1434,239,1361,1210,1305,204,497,1175,1270,-1,1252,1067],[685,1285,1440,-1,1443,1499,1437,1250,599,1234,1329,1343,1303,-1,1252,1124,-1],[700,1440,1285,1400,1174,566,1250,1437,1171,563,1159,1311,1325,1285,1124,0,-1],[1474,571,1400,1309,1323,1283,584,1149,1397,1171,563,1183,1197,1157,-1,36,-1],[1489,1434,1208,643,657,617,1183,616,1371,1295,1069,461,92,451,1044,13,-1],[1474,1449,1223,615,609,605,1198,-1,1348,1331,1105,497,128,487,1080,-1,-1],[-1,1440,1208,675,689,649,1183,1405,-1,1308,1082,474,105,464,1057,-1,-1],[-1,-1,1440,1174,566,197,1405,1149,1365,1139,531,162,521,1114,-1,-1,-1],[-1,-1,-1,1464,1478,1438,197,1365,1149,531,162,521,1114,-1,-1,-1,-1],[-1,-1,-1,-1,1424,1438,1398,1172,580,1173,1187,1147,-1,-1,-1,-1,-1]],.b3 22 10 0 0 3100 21 43 65 [] [(4,167),(11,161),(12,60),(14,61),(15,161),(19,161),(25,161),(28,57),(34,61),(36,110),(44,0),(46,57),(52,61),(55,161),(61,130),(65,161),(66,60),(68,53),(69,129),(76,76)] [(2,281),(3,459),(4,452),(5,412),(6,233),(10,445),(11,32),(15,32),(16,308),(26,359),(27,486),(35,351),(36,395),(44,285),(45,449),(53,328),(55,32),(61,36),(64,272),(65,32),(69,0),(70,276),(74,199),(75,440),(76,391),(77,416),(78,152)] [(1,2650),(2,2561),(3,1899),(4,1547),(5,1861),(6,2521),(7,2561),(17,2537),(18,2522),(26,2472),(27,1861),(35,1757),(36,1531),(44,1449),(45,1844),(53,1775),(61,0),(63,2598),(73,2627),(74,2469),(75,1869),(76,1541),(77,1878),(78,2452)] [[-1,-1,-1,-1,-1,-1,448,626,-1,579,400,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,442,620,613,573,520,620,613,573,394,-1,-1,-1,-1],[-1,-1,-1,606,620,613,573,606,193,469,620,613,573,469,-1,-1,-1],[-1,-1,606,338,653,509,469,290,606,342,520,513,518,420,520,-1,-1],[-1,-1,647,569,562,547,647,89,506,520,512,459,452,412,512,520,-1],[-1,647,556,455,616,509,556,647,-1,512,520,513,495,346,446,512,-1],[-1,556,610,509,620,613,610,556,506,446,589,582,542,389,489,446,359],[596,610,606,193,442,620,613,610,575,588,581,541,362,197,438,489,351],[-1,543,193,606,505,92,498,607,558,583,368,85,361,437,197,489,-1],[559,647,433,193,360,601,552,616,501,601,552,577,313,412,488,481,328],[-1,556,647,546,601,552,615,525,333,446,601,552,577,404,480,415,-1],[-1,610,556,455,562,448,524,579,93,489,501,452,477,338,414,458,-1],[-1,-1,610,550,501,526,578,57,333,93,489,440,391,416,457,-1,-1],[-1,-1,433,256,525,448,473,209,437,260,501,452,477,213,406,-1,-1],[-1,-1,-1,433,601,552,577,401,161,437,570,521,546,405,-1,-1,-1],[-1,-1,-1,-1,360,601,552,577,493,569,520,545,281,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,275,516,-1,492,228,-1,-1,-1,-1,-1,-1]],.b3 23 22 0 0 3815 22 45 68 [] [(4,168),(13,2103),(20,2205),(21,2263),(22,2205),(23,2263),(24,2205),(29,2263),(33,2263),(36,118),(37,2103),(38,2205),(42,2205),(43,2099),(44,0),(47,2263),(51,2263),(56,2205),(57,2263),(58,2205),(59,2263),(60,2205),(67,2099),(76,107)] [(4,168),(12,973),(13,983),(14,973),(20,925),(24,925),(28,973),(34,973),(36,118),(37,983),(43,979),(44,0),(46,973),(52,973),(56,925),(60,925),(66,973),(67,979),(68,965),(76,107)] [(4,168),(12,637),(13,591),(14,637),(15,498),(19,501),(20,477),(24,477),(25,498),(28,637),(34,637),(36,118),(37,591),(43,587),(44,0),(46,637),(52,637),(55,501),(56,477),(60,477),(66,637),(67,587),(68,629),(76,107)] [[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1141,2271,1141,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,2373,3076,2373,3076,2373,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,3178,3236,3246,3236,3246,3236,3178,-1,-1,-1,-1,-1],[-1,-1,-1,-1,286,3236,3246,3236,3130,3236,3246,3236,168,-1,-1,-1,-1],[-1,-1,-1,3178,3236,3178,3236,3178,3188,3178,3236,3178,3236,3178,-1,-1,-1],[-1,-1,2323,3236,3246,3236,3246,3236,3130,3236,3246,3236,3242,3236,2205,-1,-1],[-1,1091,3076,3246,3236,3178,3236,3246,3236,3246,3236,3178,3236,3242,3072,973,-1],[-1,2221,2323,3236,3130,3188,3130,3236,3130,3236,3130,3188,3130,3236,2205,2099,-1],[-1,1091,3076,3246,3236,3178,3236,3246,3236,3242,3236,3178,3236,3242,3072,973,-1],[-1,-1,2323,3236,3246,3236,3246,3236,3130,3236,3242,3228,3242,3236,2205,-1,-1],[-1,-1,-1,3178,3236,3178,3236,3178,3188,3178,3236,3178,3236,3178,-1,-1,-1],[-1,-1,-1,-1,225,3236,3242,3228,3130,3236,3242,3228,107,-1,-1,-1,-1],[-1,-1,-1,-1,-1,3178,3236,3242,3236,3242,3228,3170,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,2312,3072,2312,3064,2312,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1080,2206,1072,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]],.b3 25 20 0 0 1338 24 49 74 [] [(4,168),(11,453),(12,541),(13,479),(14,541),(15,450),(19,453),(20,349),(24,349),(25,450),(28,541),(34,541),(36,118),(37,479),(43,475),(44,0),(46,541),(52,541),(55,460),(56,349),(61,418),(65,453),(66,541),(67,475),(68,533),(69,419),(76,107)] [(2,760),(3,730),(4,665),(5,683),(6,714),(10,797),(16,623),(18,692),(26,665),(27,634),(35,584),(36,618),(44,482),(45,617),(53,548),(55,558),(61,0),(64,624),(70,503),(74,591),(75,622),(76,509),(77,599),(78,543)] [(2,240),(3,252),(4,172),(5,252),(6,259),(10,254),(16,186),(18,277),(26,229),(27,197),(36,181),(45,170),(55,170),(61,116),(64,131),(70,131),(74,133),(75,80),(76,0),(77,80),(78,175)] [[-1,-1,-1,-1,-1,-1,928,898,-1,851,882,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,1213,1301,1271,1301,1271,1255,1224,1255,1164,-1,-1,-1,-1],[-1,-1,-1,1250,1338,1276,1338,1247,1109,1210,1180,1115,1164,1164,-1,-1,-1],[-1,-1,1250,1301,1271,1233,1224,1255,1247,1301,1271,1206,1224,1255,1115,-1,-1],[-1,1145,1338,1239,1209,1175,1162,1193,1338,1235,1205,1140,1158,1189,1164,1115,-1],[-1,1233,1276,1301,1271,1206,1224,1255,1272,1301,1271,1206,1224,1255,1098,1206,-1],[810,1175,1338,1220,1190,1158,1143,1175,1338,1178,1148,1089,1101,1132,1164,1140,665],[752,1233,1257,1146,1213,1301,1271,1293,1263,1255,1216,1247,1133,450,1041,1206,584],[-1,1175,1041,1250,1338,1272,1330,1216,1008,1125,1164,1098,1156,1042,450,1125,-1],[735,1159,1145,1233,1167,1225,1163,1159,1163,1084,1140,1206,1140,1198,1084,1023,548],[-1,1158,1165,1175,1109,1167,1053,1158,1165,1089,1072,1125,1059,1117,1044,1089,-1],[-1,1077,1103,1159,1163,1151,1140,1084,1099,1132,1163,1050,1140,1084,978,966,-1],[-1,-1,1165,1158,1101,1150,1078,1022,1165,1066,1097,1089,1074,1081,1044,-1,-1],[-1,-1,1084,1132,1163,1050,1140,1084,1042,1132,1163,1050,1140,1084,921,-1,-1],[-1,-1,-1,1077,1165,1099,1157,1043,892,1009,1044,978,1036,961,-1,-1,-1],[-1,-1,-1,-1,1044,1132,1163,1124,1155,1084,1132,1076,962,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,698,729,-1,706,650,-1,-1,-1,-1,-1,-1]],.b3 26 12 0 0 3846 25 51 77 [] [(3,160),(4,234),(5,112),(11,232),(12,44),(14,63),(15,229),(19,230),(25,229),(27,136),(28,30),(34,33),(35,0),(36,183),(44,68),(45,142),(46,30),(52,33),(53,19),(55,230),(61,198),(65,230),(66,44),(68,38),(69,197),(75,139),(76,173),(77,116)] [(2,556),(3,588),(4,517),(5,540),(6,457),(10,642),(16,432),(26,492),(27,578),(35,443),(36,465),(44,351),(45,577),(53,455),(55,68),(61,0),(64,469),(70,400),(74,469),(75,569),(76,456),(77,544),(78,378)] [(1,3208),(2,2837),(3,2015),(4,1616),(5,1927),(6,2784),(7,3119),(17,3095),(18,2523),(26,2822),(27,1456),(35,1902),(36,879),(44,1505),(45,1600),(53,2026),(61,0),(63,3156),(73,3189),(74,2716),(75,1957),(76,1580),(77,1915),(78,2687)] [[-1,-1,-1,-1,-1,716,790,822,700,774,691,569,-1,-1,-1,-1,-1],[-1,-1,-1,-1,802,876,754,772,785,817,746,769,686,-1,-1,-1,-1],[-1,-1,-1,874,818,747,770,871,-1,785,817,746,769,686,-1,-1,-1],[-1,-1,872,738,812,690,593,487,871,589,724,603,677,555,721,-1,-1],[-1,778,810,771,700,723,807,568,675,722,675,656,585,608,672,721,-1],[-1,825,698,737,811,689,694,807,628,710,621,615,689,567,580,672,492],[-1,784,809,786,818,747,806,694,675,754,786,715,738,655,684,580,560],[761,807,872,300,786,818,747,806,840,785,714,737,654,229,630,684,511],[720,608,298,872,686,695,729,839,704,778,656,573,470,629,229,690,462],[760,808,699,-1,781,815,758,776,698,798,722,773,607,530,689,641,523],[-1,695,808,699,799,686,775,663,597,698,798,685,773,608,640,549,-1],[-1,807,695,717,751,694,662,775,101,685,602,582,616,559,548,653,-1],[-1,611,807,752,639,727,774,542,502,488,685,637,524,612,652,419,-1],[-1,-1,699,716,750,693,574,408,667,502,602,594,628,571,598,-1,-1],[-1,-1,-1,699,799,686,774,666,-1,667,767,654,742,597,-1,-1,-1],[-1,-1,-1,-1,699,799,686,774,666,766,653,741,575,-1,-1,-1,-1],[-1,-1,-1,-1,-1,608,642,742,685,717,551,494,-1,-1,-1,-1,-1]],.b3 27 18 0 0 1395 26 53 80 [] [(3,129),(4,168),(5,92),(11,37),(15,142),(19,0),(25,60),(27,148),(35,57),(36,136),(44,66),(45,169),(53,91),(55,43),(61,72),(65,131),(69,183),(75,194),(76,191),(77,181)] [(1,1142),(2,1042),(3,386),(4,42),(5,423),(6,1032),(7,1086),(17,1063),(26,1135),(27,213),(35,314),(36,10),(44,155),(45,323),(53,421),(61,161),(63,1144),(73,1207),(74,994),(75,363),(76,0),(77,511),(78,1046)] [(3,121),(4,160),(5,85),(11,0),(15,40),(19,10),(25,55),(27,140),(35,49),(36,128),(44,58),(45,161),(53,83),(55,79),(61,92),(65,64),(69,71),(75,187),(76,183),(77,173)] [[-1,-1,-1,-1,1271,1310,1234,1134,552,1161,1215,1254,1178,-1,-1,-1,-1],[-1,-1,-1,1179,1079,423,79,1284,1184,1123,184,1192,1231,1228,-1,-1,-1],[-1,-1,1142,1042,386,42,423,1032,1202,1102,1100,1264,1303,1227,1205,-1,-1],[-1,1290,1190,534,381,571,1180,1234,-1,1199,1172,443,482,480,1277,1143,-1],[-1,1278,1178,522,178,559,1168,1222,1211,1208,1108,452,323,489,1098,1195,1120],[-1,1311,1211,555,491,592,1201,1255,1283,1233,1133,550,589,514,1123,1177,1192],[-1,10,1185,1085,429,85,466,1075,1271,1114,458,329,495,1104,1158,215,1201],[349,323,-1,1273,1312,1236,173,1325,1304,1217,225,606,1215,1269,-1,1135,1226],[471,-1,1181,-1,1336,1375,1323,1223,640,1226,1280,1277,1267,-1,1246,1207,478],[459,1144,-1,1244,1031,400,37,1349,1136,505,1266,1257,1254,1244,1318,386,487],[1292,53,1207,994,363,0,511,1046,1267,1054,445,1329,1326,1316,497,227,-1],[1280,1355,1142,511,404,659,1194,395,1210,1264,1051,508,505,568,1103,493,-1],[1313,1343,1130,499,201,647,1182,-1,1235,1273,1060,429,346,577,1112,-1,-1],[-1,1376,1163,532,514,680,1215,1216,-1,1298,1085,615,612,602,1137,-1,-1],[-1,-1,1275,1037,406,43,1327,1089,1279,1066,435,352,583,1118,-1,-1,-1],[-1,-1,-1,1338,1335,1325,131,1390,1177,546,183,694,1229,-1,-1,-1,-1],[-1,-1,-1,-1,1401,1398,1388,1175,705,1240,1237,1227,-1,-1,-1,-1,-1]]]
set_option maxRecDepth 200000 in
private def h3_f3_menus2 : List (List Nat) := [[],[],[],[],[],[5],[6],[7],[8],[26],[9],[5,10],[11],[6,12],[27],[7,28],[13],[5,8,15],[14],[],[6,29],[9,30],[31],[],[32],[11,33],[8,34],[6,12,16],[17],[],[18],[7,19,28],[9,20],[13,21],[6,22],[],[23],[14,24],[11,25],[],[],[5,6,12,29],[],[9,30],[8,27],[31],[],[],[6],[26,32],[13],[11,33],[],[5,8,15,34],[9],[6,7,12,16],[14],[17],[],[],[],[18],[6,8,29],[7,19,28],[11],[5,9,20,30],[],[13,21],[31],[6,12,22,26],[],[],[],[23],[27,32],[14,24],[6,9],[5,11,25,33],[],[],[8,34]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s1 : checkS1 h3_f3_pins 4096 295618 h3_f3_rows1 h3_f3_cols1 h3_f3_forbMs h3_f3_domMs h3_f3_bands1 h3_f3_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_gap1 : (decide (sumI h3_f3_rows1 + sumI h3_f3_cols1 + sumElem (fun b => b.mX + b.mY) h3_f3_bands1 - 4096 * (4 * (298863 + 1)) ≤ 295618)) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_dm : checkDomMasks h3_f3_domL h3_f3_domMs = true := by rfl
private theorem h3_f3_ok_domL : h3_f3_domL.length = 81 := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_nb : checkS2NoBands h3_f3_pins 1 h3_f3_rows2 h3_f3_cols2 h3_f3_domL h3_f3_bands2 h3_f3_menus2 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_b0 : (h3_f3_bands2.take 15).all (fun b => b.verify h3_f3_pins h3_f3_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_b1 : ((h3_f3_bands2.drop 15).take 11).all (fun b => b.verify h3_f3_pins h3_f3_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_b2 : (((h3_f3_bands2.drop 15).drop 11).take 2).all (fun b => b.verify h3_f3_pins h3_f3_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_b3 : ((((h3_f3_bands2.drop 15).drop 11).drop 2).take 2).all (fun b => b.verify h3_f3_pins h3_f3_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_b4 : (((((h3_f3_bands2.drop 15).drop 11).drop 2).drop 2).take 2).all (fun b => b.verify h3_f3_pins h3_f3_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_b5 : ((((((h3_f3_bands2.drop 15).drop 11).drop 2).drop 2).drop 2).take 2).all (fun b => b.verify h3_f3_pins h3_f3_domL 1) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_s2_b6 : ((((((h3_f3_bands2.drop 15).drop 11).drop 2).drop 2).drop 2).drop 2).all (fun b => b.verify h3_f3_pins h3_f3_domL 1) = true := by rfl
private theorem h3_f3_ok_s2 : checkS2 h3_f3_pins 1 h3_f3_rows2 h3_f3_cols2 h3_f3_domL h3_f3_bands2 h3_f3_menus2 = true :=
  checkS2_of_parts h3_f3_ok_s2_nb (list_all_of_take_drop 15 _ h3_f3_ok_s2_b0 (list_all_of_take_drop 11 _ h3_f3_ok_s2_b1 (list_all_of_take_drop 2 _ h3_f3_ok_s2_b2 (list_all_of_take_drop 2 _ h3_f3_ok_s2_b3 (list_all_of_take_drop 2 _ h3_f3_ok_s2_b4 (list_all_of_take_drop 2 _ h3_f3_ok_s2_b5 h3_f3_ok_s2_b6))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h3_f3_ok_tot2 : (decide (sumI h3_f3_rows2 + sumI h3_f3_cols2 + sumElem BandAny.margin h3_f3_bands2 < 1 * (4 * (298863 + 1)))) = true := by rfl
private theorem h3_f3_kill (q : Bij81) (ob : ObeysPins h3_f3_pins q.f) (hforb : ∀ i, i < 81 → (nthD h3_f3_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298863 + 1) :=
  kill_by_S1S2 h3_f3_ok_s1 (of_decide_eq_true h3_f3_ok_gap1) h3_f3_ok_dm h3_f3_ok_domL h3_f3_ok_s2 (of_decide_eq_true h3_f3_ok_tot2) (by decide) (by decide) q ob hforb

private theorem toBij81_of_finProd (q : Fin (9*9) ≃ Fin 9 × Fin 9) (i s : Fin 81)
    (h : (q.trans finProdFinEquiv) i = s) : (toBij81 q).f i.val = s.val := by
  have h1 : (toBij81 q).f i.val = (finProdFinEquiv (q i)).val := by
    rw [toBij81_apply]; simp [finProdFinEquiv]; omega
  rw [h1]; exact congrArg Fin.val h

private theorem forb_zero (q : Bij81) (forbMs : List Nat) (h : forbMs = List.replicate 81 0) :
    ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false := by
  subst h; intro i _
  have h0 : ∀ (n k : Nat), nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

private theorem obeys_9 (q : Bij81) {s19 s23 s29 s35 s39 s47 s59 s71 s79 : Nat}
    (h19 : q.f 19 = s19) (h23 : q.f 23 = s23) (h29 : q.f 29 = s29)
    (h35 : q.f 35 = s35) (h39 : q.f 39 = s39) (h47 : q.f 47 = s47)
    (h59 : q.f 59 = s59) (h71 : q.f 71 = s71) (h79 : q.f 79 = s79) :
    ObeysPins [(19,s19),(23,s23),(29,s29),(35,s35),(39,s39),(47,s47),(59,s59),(71,s71),(79,s79)] q.f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem solve_core : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1.H3 := by
  intro q h59 h71 h79 hrooms
  rcases hrooms with ⟨h35, hmem⟩
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
  have hscore := four_val_eq_scoreLHS q
  have hb59 : (toBij81 q).f 59 = 0 := by simpa [h59] using toBij81_apply q 59
  have hb71 : (toBij81 q).f 71 = 8 := by simpa [h71] using toBij81_apply q 71
  have hb79 : (toBij81 q).f 79 = 9 := by simpa [h79] using toBij81_apply q 79
  have hb35 : (toBij81 q).f 35 = 72 := toBij81_of_finProd q 35 72 h35
  have hlt : scoreLHS (toBij81 q).f < 4 * (298863 + 1) := by
    rcases hmem with ⟨h29, h39, h47, h19, h23⟩ | ⟨h29, h39, h47, h19, h23⟩ | ⟨h29, h39, h47, h19, h23⟩
    · exact h3_f1_kill (toBij81 q) (obeys_9 (toBij81 q)
        (toBij81_of_finProd q 19 62 h19) (toBij81_of_finProd q 23 18 h23) (toBij81_of_finProd q 29 71 h29)
        hb35 (toBij81_of_finProd q 39 80 h39) (toBij81_of_finProd q 47 79 h47)
        hb59 hb71 hb79) (forb_zero _ _ rfl)
    · exact h3_f2_kill (toBij81 q) (obeys_9 (toBij81 q)
        (toBij81_of_finProd q 19 62 h19) (toBij81_of_finProd q 23 18 h23) (toBij81_of_finProd q 29 79 h29)
        hb35 (toBij81_of_finProd q 39 71 h39) (toBij81_of_finProd q 47 80 h47)
        hb59 hb71 hb79) (forb_zero _ _ rfl)
    · exact h3_f3_kill (toBij81 q) (obeys_9 (toBij81 q)
        (toBij81_of_finProd q 19 62 h19) (toBij81_of_finProd q 23 54 h23) (toBij81_of_finProd q 29 79 h29)
        hb35 (toBij81_of_finProd q 39 71 h39) (toBij81_of_finProd q 47 80 h47)
        hb59 hb71 hb79) (forb_zero _ _ rfl)
  dsimp only
  omega

end H3R1H3

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1.H3 :=
  H3R1H3.solve_core
