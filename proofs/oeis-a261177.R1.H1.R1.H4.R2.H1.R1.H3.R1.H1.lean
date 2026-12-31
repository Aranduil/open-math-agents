import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1

namespace H3R1H1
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

private def h1_7_c36_pins : List (Nat × Nat) := [(59,0),(71,8),(79,7)]
private def h1_7_c36_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4722366482869645213696,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h1_7_c36_rows1 : List Int := [0,1280,1744,3024,2144,5904,2224,3806,1493,6338,-5661,12559,-5167,6453,9488,9656,-6787,14387,-5217,11582,8933,6881,-6370,17972,4622,7773,9446,14635,-3974,17826,-3478,13256,9420,6307,11669,15670,-1990,8033,9273,10862,0,19088,0,11287,15758,1164,0,20114,2224,13882,3423,12372,0,19243,6339,18161,4962,1754,0,114944,0,2234,15550,13699,6606,19520,0,11364,3849,20400,0,110336,0,3834,16440,13082,6499,20426,0,80200,9686]
private def h1_7_c36_cols1 : List Int := [0,42400,29494,22884,20870,22884,29519,0,0,42393,25165,15288,10176,8664,10176,15288,25165,42393,29570,15288,7280,3656,2592,3656,7280,15288,29592,22886,10177,3656,1296,648,1296,3656,10177,22898,20979,8664,2592,648,0,648,2592,8664,20961,22928,10179,3656,1296,648,1296,3656,10179,22940,29645,15288,7280,3656,2592,3656,7280,15288,29667,42540,25244,15288,10180,8664,10180,15288,25244,42540,62566,42546,29639,22948,20955,22948,29664,42539,62537]
set_option maxRecDepth 200000 in
private def h1_7_c36_bands1 : List Band1 := [⟨8,8,(-80),(-50),[7,15,23,31,39,47,55,63],[71,79],[[85,1039,801,1038,943,1037,801,1035,0],[58,0,57,21,56,20,54,22,53],[1601,1565,1599,622,0,622,1597,1533,1563],[330,298,114,296,0,295,97,293,324],[0,954,1909,1877,2578,3533,5418,6677,7057],[4574,4443,3040,908,0,947,2933,4441,4568],[1523,1426,1521,567,0,663,1518,1364,1517],[89,57,25,55,0,54,22,51,83]],[[0,1059,977,1059,967,1059,977,1059,40],[82,0,82,59,82,59,51,29,51],[1796,1254,1352,479,0,692,1796,1774,1796],[234,194,152,234,0,234,152,194,234],[4047,4047,3171,1471,0,191,1872,1994,975],[4527,4133,2616,794,0,912,2826,4405,4527],[1502,1347,1502,540,0,658,1502,1390,1502],[27,27,27,27,0,27,27,27,27]],[[0],[85,1039,801,1038,943,1037,801,1035,0],[143,1097,1039,1096,1060,1095,1059,1094,1061,1093,1060,1091,1059,1090,1057,1088,53],[1744,2698,2662,2697,2661,2696,2660,2695,2662,2694,2661,2692,2660,2691,2658,2690,2657,2688,2656,2687,2654,2685,2621,2651,1616],[2074,3028,2996,3027,2995,3026,2994,3025,2993,3024,2992,3022,2990,3021,2989,3020,2988,3018,2986,3017,2985,3015,2983,3014,2982,3012,2980,3011,2978,3009,2945,2975,1940],[2074,3028,3983,4937,4905,5607,7492,8751,9705,10085,10053,10084,10052,10083,10051,10082,10050,10081,10049,10079,10047,10078,10046,10077,10045,10075,10043,10074,10042,10072,10040,10071,10039,10069,10037,10068,10035,10066,10002,10032,8997],[6648,7602,8557,9511,9479,10181,12066,13325,14279,14659,14627,14658,14626,14657,14625,14656,14624,14655,14623,14653,14621,14652,14620,14651,14619,14649,14617,14648,14616,14646,14614,14645,14613,14643,14611,14642,14610,14640,14608,14639,14607,14637,14605,14636,14603,14634,14570,14600,13565],[8171,9125,10080,11034,11002,11704,13589,14848,15802,16182,16150,16181,16149,16180,16148,16179,16147,16178,16146,16176,16144,16175,16143,16174,16142,16172,16140,16171,16139,16169,16137,16168,16136,16166,16134,16165,16133,16163,16131,16162,16130,16160,16128,16159,16127,16157,16125,16156,16124,16154,16122,16153,16120,16151,16087,16117,15082],[8260,9214,10169,11123,11091,11793,13678,14937,15891,16271,16239,16270,16238,16269,16237,16268,16236,16267,16235,16265,16233,16264,16232,16263,16231,16261,16229,16260,16228,16258,16226,16257,16225,16255,16223,16254,16222,16252,16220,16251,16219,16249,16217,16248,16216,16246,16214,16245,16213,16243,16211,16242,16210,16240,16208,16239,16207,16237,16205,16236,16203,16234,16170,16200,15165]],[[0],[0,1059,977,1059,967,1059,977,1059,40],[82,1141,1059,1141,1118,1141,1118,1141,1118,1141,1118,1141,1118,1110,1088,1110,91],[1878,2937,2855,2937,2914,2937,2914,2937,2915,2937,2915,2937,2915,2937,2915,2937,2915,2937,2915,2937,2914,2906,2884,2906,1887],[2112,3171,3131,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3171,3149,3171,3148,3140,3118,3140,2121],[6159,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7218,7195,7187,7187,7187,6311,5292,5142,5134,5112,5134,4115,3096],[10686,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11745,11722,11714,11714,11714,10838,9819,9669,9661,9639,9661,8642,7623],[12188,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13247,13224,13216,13216,13216,12340,11321,11171,11163,11141,11163,10144,9125],[12215,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13274,13251,13243,13243,13243,12367,11348,11198,11190,11190,11190,10171,9152]],16219,13274⟩,⟨9,12,(-72),(-56),[8,17,26,35,44,53,62,80],[71],[[85,1711,1664,1719,1720,1717,1675,1707,0],[350,303,335,286,0,263,306,290,291],[262,215,0,240,233,225,27,202,203],[1722,1776,1729,147,0,2936,4562,6189,6181],[719,659,704,428,0,428,669,667,659],[2213,2230,1949,702,0,707,1951,2185,2178],[504,142,489,295,0,298,460,103,445],[111,5,0,89,82,74,26,4,52]],[[0,1731,1659,1740,1744,1740,1659,1731,18],[249,211,241,191,0,195,224,219,215],[280,242,41,267,263,258,0,229,246],[5362,5358,3644,2129,0,351,1503,2112,1214],[672,512,684,407,0,415,667,520,659],[2169,2164,1911,643,0,638,1885,2138,2134],[479,431,471,273,0,281,454,406,445],[191,107,0,178,174,169,20,109,157]],[[0],[85,1711,1664,1719,1720,1717,1675,1707,0],[435,2061,2014,2069,2070,2067,2055,2057,2010,2042,2026,2023,2011,2013,1997,1998,291],[697,2323,2276,2331,2332,2329,2317,2319,2307,2304,2297,2290,2282,2275,2267,2260,2253,2246,2238,2231,2223,2216,2200,2201,494],[2419,4045,4099,4053,4107,4108,5259,6886,8512,8504,8520,8521,8518,8510,8508,8500,8493,8486,8479,8471,8464,8456,8449,8442,8435,8427,8420,8412,8405,8397,8390,8382,6675],[3138,4764,4818,4772,4826,4827,5978,7605,9231,9223,9239,9240,9237,9229,9227,9219,9212,9205,9198,9190,9183,9175,9168,9161,9154,9146,9139,9131,9124,9116,9109,9102,9094,9087,9079,9072,9064,9057,9049,9041,7334],[5351,6977,7031,7048,7039,7056,8191,9818,11444,11461,11453,11469,11470,11467,11459,11457,11449,11442,11435,11428,11420,11413,11405,11398,11391,11384,11376,11369,11361,11354,11346,11339,11332,11324,11317,11309,11302,11294,11287,11280,11272,11265,11257,11250,11242,11235,11227,11219,9512],[5855,7481,7535,7552,7543,7560,8695,10322,11948,11965,11957,11973,11974,11971,11963,11961,11953,11946,11939,11932,11924,11917,11909,11902,11895,11888,11880,11873,11865,11858,11851,11844,11836,11829,11821,11814,11806,11799,11792,11784,11777,11769,11762,11754,11747,11740,11732,11725,11717,11710,11702,11695,11687,11680,11672,11664,9957],[5966,7592,7646,7663,7654,7671,8806,10433,12059,12076,12068,12084,12085,12082,12074,12072,12064,12057,12050,12043,12035,12028,12021,12014,12006,11999,11991,11984,11977,11970,11962,11955,11947,11940,11933,11926,11918,11911,11903,11896,11888,11881,11874,11866,11859,11851,11844,11836,11829,11822,11814,11807,11799,11792,11784,11777,11769,11762,11754,11747,11739,11732,11724,11716,10009]],[[0],[0,1731,1659,1740,1744,1740,1659,1731,18],[249,1980,1942,1989,1993,1989,1985,1981,1950,1972,1968,1964,1959,1955,1950,1946,233],[529,2260,2222,2269,2273,2269,2265,2261,2256,2252,2248,2244,2239,2235,2231,2227,2222,2218,2214,2210,2205,2201,2196,2192,479],[5891,7622,7618,7631,7635,7631,7627,7623,7619,7614,7610,7606,7602,7597,7593,7589,7585,7580,7576,7572,7568,7563,7559,7554,7550,5837,4322,4317,4313,4308,4304,3406,1693],[6563,8294,8290,8306,8307,8315,8319,8315,8311,8307,8303,8298,8294,8290,8286,8282,8278,8273,8269,8265,8261,8256,8252,8248,8244,8239,8235,8231,8227,8222,8218,8213,8209,6496,4981,4976,4972,4967,4963,4065,2352],[8732,10463,10459,10475,10476,10484,10488,10484,10480,10476,10472,10467,10463,10459,10455,10451,10447,10442,10438,10434,10430,10425,10421,10417,10413,10408,10404,10400,10396,10391,10387,10382,10378,10373,10369,10365,10361,10356,10352,10347,10343,8630,7115,7110,7106,7101,7097,6199,4486],[9211,10942,10938,10954,10955,10963,10967,10963,10959,10955,10951,10947,10943,10938,10934,10930,10926,10922,10918,10913,10909,10905,10901,10896,10892,10888,10884,10879,10875,10871,10867,10862,10858,10854,10850,10845,10841,10836,10832,10827,10823,10819,10815,10810,10806,10801,10797,10792,10788,9075,7560,7555,7551,7546,7542,6644,4931],[9402,11133,11129,11145,11146,11154,11158,11154,11150,11146,11142,11138,11134,11129,11125,11121,11117,11113,11109,11104,11100,11096,11092,11087,11083,11079,11075,11070,11066,11062,11058,11053,11049,11045,11041,11036,11032,11028,11024,11019,11015,11011,11007,11002,10998,10993,10989,10984,10980,10976,10972,10967,10963,10958,10954,10949,10945,9232,7717,7712,7708,7703,7699,6801,5088]],11918,11066⟩,⟨10,8,(-64),(-50),[9,19,29,39,49,69],[59,79],[[106,460,460,460,460,460,460,460,0],[0,353,1374,1884,2036,2836,3346,3346,3346],[1248,1759,1335,288,0,1273,2199,3575,3575],[0,1374,1375,1463,1508,2837,3858,4721,4722],[363,363,180,364,0,364,134,342,357],[3826,3826,2664,1021,0,1021,2632,3826,3827]],[[0,483,483,483,483,483,483,483,18],[0,163,646,646,466,849,1389,1313,1389],[761,1830,1512,306,0,1343,3220,4529,4529],[1623,1623,1158,692,692,692,0,227,227],[314,313,192,314,0,314,167,327,327],[3717,3717,2569,920,0,920,2544,3730,3730]],[[0],[106,460,460,460,460,460,460,460,0],[106,460,1480,1990,2344,2942,3452,3806,3806,3806,3806,3806,3806,3806,3806,3806,3346],[1354,1865,2728,3239,3749,4190,4701,5211,5565,5565,5565,5919,6517,7027,7381,7381,7381,7381,7381,7381,7381,7381,7381,7381,6921],[1354,2728,3239,4102,4613,5123,5564,6075,6586,7449,7960,8470,8911,9422,9932,10286,10287,10287,10640,11238,11748,12102,12103,12103,12103,12103,12103,12103,12103,12103,12103,12103,11643],[1717,3091,3602,4465,4976,5486,5927,6438,6949,7812,8323,8833,9274,9785,10295,10649,10650,10650,11003,11601,12111,12465,12466,12466,12466,12467,12467,12467,12467,12467,12467,12467,12467,12467,12467,12467,12467,12460,12460,12460,12000],[5543,6917,7428,8291,8802,9312,9753,10264,10775,11638,12149,12659,13100,13611,14121,14475,14476,14476,14829,15427,15937,16291,16292,16292,16292,16293,16293,16293,16293,16293,16293,16293,16293,16294,16294,16294,16294,16294,16294,16294,16294,16294,16294,16294,16294,16287,16287,16287,15827]],[[0],[0,483,483,483,483,483,483,483,18],[0,483,646,1129,1129,1129,1389,1872,1872,1872,1872,1872,1872,1872,1872,1872,1407],[761,1830,2313,2476,2959,2959,3220,4529,5012,5175,5658,5658,5658,5918,6401,6401,6401,6401,6401,6401,6401,6401,6401,6401,5936],[2384,3453,3936,4099,4582,4582,4843,6152,6635,6798,7281,7281,7281,7541,8024,8024,8024,8024,8024,8024,8024,8024,8024,8024,8024,7559,7094,7093,7093,6628,6628,6628,6163],[2698,3767,4250,4413,4896,4896,5157,6466,6949,7112,7595,7595,7595,7855,8338,8338,8338,8338,8338,8338,8338,8351,8351,8351,8351,8351,8351,8351,8351,8351,8351,8351,8351,7886,7421,7420,7420,6955,6955,6955,6490],[6415,7484,7967,8130,8613,8613,8874,10183,10666,10829,11312,11312,11312,11572,12055,12055,12055,12055,12055,12055,12055,12068,12068,12068,12068,12068,12068,12068,12081,12081,12081,12081,12081,12081,12081,12081,12081,12081,12081,12081,12081,11616,11151,11150,11150,10685,10685,10685,10220]],16293,12068⟩,⟨11,20,(-56),(-56),[10,21,32,43,54,65,76],[],[[85,3835,4011,4011,4011,4011,4011,3835,0],[43,219,219,106,162,104,219,219,0],[0,160,77,123,19,160,155,160,15],[534,347,33,534,403,534,0,310,534],[85,460,460,410,204,409,460,460,0],[1920,1920,1758,563,0,601,1840,1920,1920],[85,379,379,299,299,281,379,379,0]],[[0,3859,4035,4035,4035,4035,4035,3859,17],[0,176,176,64,176,64,176,176,39],[13,137,133,137,137,137,133,137,0],[451,235,25,451,348,451,0,235,451],[0,274,274,226,226,226,274,274,17],[1792,1792,1712,601,0,601,1712,1792,1792],[0,402,402,322,322,322,402,402,17]],[[0],[85,3835,4011,4011,4011,4011,4011,3835,0],[128,3878,4054,4230,4230,4230,4230,4230,4230,4230,4230,4230,4230,4230,4054,3835,0],[128,3878,4054,4230,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4390,4245,4069,3850,15],[662,4412,4588,4764,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4924,4779,4603,4384,549],[747,4497,4872,5048,5224,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5384,5239,5063,4844,4384,549],[2667,6417,6792,6968,7144,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7304,7159,6983,6764,6304,2469],[2752,6502,6877,7171,7347,7523,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7683,7538,7362,7143,6764,6304,2469]],[[0],[0,3859,4035,4035,4035,4035,4035,3859,17],[0,3859,4035,4211,4211,4211,4211,4211,4211,4211,4211,4211,4211,4211,4074,3898,56],[13,3872,4048,4224,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4348,4211,4074,3898,56],[464,4323,4499,4675,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4799,4662,4525,4349,507],[464,4323,4597,4773,4949,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,5073,4936,4799,4623,4366,524],[2256,6115,6389,6565,6741,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6865,6728,6591,6415,6158,2316],[2256,6115,6517,6791,6967,7143,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7267,7130,6993,6817,6560,6175,2333]],7683,7267⟩,⟨12,8,(-48),(-32),[11,23,35,47],[59,71],[[322,291,72,406,224,366,0,216,264],[142,145,72,40,32,0,3,35,84],[534,1304,751,1276,1267,0,916,1316,1319],[142,146,73,41,32,0,3,35,84]],[[201,233,26,275,170,275,0,147,179],[1376,1088,800,512,288,128,32,0,32],[1344,1376,1088,41,512,288,128,32,0],[1376,1088,800,512,288,128,32,0,32]],[[0],[322,291,72,406,224,366,0,216,264],[464,467,436,548,551,508,511,438,406,409,441,490,401,450,267,300,348],[998,1768,1771,1740,1852,1855,1824,1827,1818,1787,1864,1867,1870,1827,1830,1757,1726,1757,1806,1809,1766,1769,1616,1664,1667],[1140,1910,1914,1917,1994,1998,2001,1970,1973,1964,2006,2010,2013,2016,1973,1976,1903,1899,1948,1952,1955,1912,1915,1842,1810,1841,1890,1893,1850,1853,1700,1748,1751]],[[0],[201,233,26,275,170,275,0,147,179],[1577,1609,1402,1651,1546,1651,1376,1523,1555,1267,979,691,467,307,211,179,211],[2921,2953,2985,2995,3027,2995,3027,2867,2899,2931,2643,2355,2067,1843,1683,1587,1555,1587,1299,691,723,499,339,243,211],[4297,4329,4361,4371,4403,4371,4403,4243,4275,4307,4019,3731,3443,3219,3059,2963,2931,2963,2675,2387,2099,1875,1715,1619,1587,1619,1331,723,755,531,371,275,243]],1810,2931⟩,⟨13,24,(-48),(-48),[12,25,38,51,64,77],[],[[85,3723,3835,3787,3773,3787,3835,3723,0],[14,48,48,0,48,0,48,48,48],[883,931,703,691,0,728,706,931,883],[357,357,33,357,206,357,0,357,357],[85,288,288,192,192,192,288,288,0],[2176,2176,1696,643,0,602,1696,2176,2176]],[[0,3746,3844,3796,3796,3796,3844,3746,17],[62,159,159,0,159,0,159,159,92],[792,889,687,616,0,616,662,889,792],[510,0,260,510,386,510,234,13,510],[0,386,386,290,215,290,386,386,17],[2104,2104,1624,575,0,575,1624,2104,2104]],[[0],[85,3723,3835,3787,3773,3787,3835,3723,0],[99,3737,3849,3883,3883,3835,3883,3883,3883,3883,3883,3835,3883,3883,3883,3771,48],[982,4620,4732,4780,4814,4814,4766,4814,4814,4814,4814,4814,4766,4814,4814,4814,4814,4814,4766,4814,4814,4814,4766,4654,931],[1339,4977,5089,5137,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5171,5123,5011,1288],[1424,5062,5265,5377,5425,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5459,5411,5299,5011,1288],[3600,7238,7441,7553,7601,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7635,7587,7475,7187,3464]],[[0],[0,3746,3844,3796,3796,3796,3844,3746,17],[62,3808,3906,4003,4003,3955,4003,4003,4003,4003,4003,3955,4003,4003,3936,3838,109],[854,4600,4698,4795,4892,4892,4844,4892,4892,4892,4892,4892,4844,4892,4892,4892,4892,4892,4844,4892,4892,4825,4728,4630,901],[1364,5110,5208,5305,5402,5402,5354,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5402,5354,5402,5402,5335,5238,5140,1411],[1364,5110,5496,5594,5691,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5788,5721,5624,5526,5157,1428],[3468,7214,7600,7698,7795,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7892,7825,7728,7630,7261,3532]],7635,7892⟩,⟨14,12,(-40),(-40),[13,27,41,55,69],[],[[85,451,421,324,345,322,421,447,0],[222,103,146,0,64,90,115,108,133],[2232,2254,1853,749,0,751,1826,2151,2177],[155,114,76,28,0,23,48,74,72],[417,404,192,48,0,48,192,336,362]],[[0,407,381,281,368,281,381,407,17],[321,295,309,159,0,270,302,283,309],[2188,2168,1926,721,0,729,1909,2149,2175],[80,61,68,20,0,13,61,42,68],[375,355,192,48,0,48,192,336,362]],[[0],[85,451,421,324,345,322,421,447,0],[307,673,643,597,567,544,643,669,567,593,554,511,537,562,555,580,133],[2539,2905,2927,2897,2851,2821,2875,2901,2923,2850,2847,2808,2769,2794,2820,2846,2834,2770,2731,2688,2714,2739,2732,2757,2310],[2694,3060,3082,3052,3011,2976,3030,3056,3078,3037,3002,2969,2924,2949,2975,3001,2995,2948,2919,2880,2869,2894,2920,2918,2906,2842,2803,2788,2813,2811,2831,2829,2382],[3111,3477,3499,3486,3456,3415,3447,3473,3495,3482,3444,3414,3373,3366,3392,3418,3440,3399,3364,3331,3286,3311,3337,3363,3357,3310,3281,3242,3231,3256,3282,3280,3268,3204,3165,3150,3175,3173,3193,3191,2744]],[[0],[0,407,381,281,368,281,381,407,17],[321,728,702,716,690,663,702,728,702,716,690,651,683,709,690,716,326],[2509,2916,2896,2904,2884,2858,2890,2916,2896,2904,2884,2891,2871,2897,2878,2904,2884,2891,2865,2832,2858,2884,2865,2891,2501],[2589,2996,2977,2984,2965,2972,2970,2996,2977,2984,2965,2972,2952,2977,2958,2984,2965,2972,2952,2959,2939,2965,2946,2972,2952,2959,2933,2945,2926,2952,2933,2959,2569],[2964,3371,3352,3359,3340,3347,3345,3371,3352,3359,3340,3347,3327,3352,3333,3359,3340,3347,3327,3334,3314,3340,3321,3347,3327,3334,3314,3321,3301,3327,3308,3334,3314,3321,3295,3307,3288,3314,3295,3321,2931]],3286,3314⟩,⟨15,16,(-40),(-40),[14,29,44,74],[59],[[154,91,64,42,62,0,64,4,68],[0,639,576,549,527,548,1688,1752,1689],[154,92,105,43,63,0,64,5,69],[632,506,590,295,0,253,542,483,547]],[[89,25,76,0,81,17,76,17,81],[13,64,0,69,120,56,315,384,320],[72,8,72,8,64,0,64,0,64],[573,509,565,239,0,265,565,501,565]],[[0],[154,91,64,42,62,0,64,4,68],[154,793,730,703,681,702,1842,1906,1843,1816,1794,1814,1752,1816,1756,1820,1757],[308,947,885,898,836,856,1996,2060,1998,2011,1949,1969,1906,1970,1911,1975,1912,1925,1863,1883,1821,1885,1825,1889,1826],[940,1579,1517,1537,1475,1488,2628,2692,2630,2650,2588,2601,2539,2602,2543,2607,2545,2565,2502,2516,2453,2517,2458,2522,2459,2479,2416,2430,2368,2432,2372,2436,2373]],[[0],[89,25,76,0,81,17,76,17,81],[102,153,89,158,209,145,404,473,409,460,396,465,401,460,401,465,401],[174,225,174,230,281,230,476,545,481,545,481,537,473,537,473,537,473,537,473,529,465,529,465,529,465],[747,798,747,803,854,803,1049,1118,1054,1118,1054,1110,1046,1110,1046,1110,1046,1110,1046,1102,1038,1102,1038,1102,1038,1102,1038,1094,1030,1094,1030,1094,1030]],2453,1038⟩,⟨16,16,(-40),(-26),[15,31,47,63],[79],[[104,40,0,84,29,44,3,18,46],[92,37,53,81,17,55,0,6,44],[197,142,0,186,122,147,105,111,149],[92,37,66,81,17,55,0,6,44]],[[48,64,0,15,79,15,30,35,99],[64,0,15,79,15,31,36,100,115],[64,0,15,20,15,31,36,51,115],[64,0,15,79,15,31,36,100,115]],[[0],[104,40,0,84,29,44,3,18,46],[196,141,157,185,121,159,165,110,148,84,99,128,73,101,47,62,90],[393,338,354,382,327,356,371,307,345,351,306,334,270,308,314,259,297,233,248,277,222,250,196,211,239],[485,430,459,474,420,448,463,422,437,452,411,426,432,400,415,374,389,395,363,378,314,352,358,316,341,277,305,321,266,294,240,255,283]],[[0],[48,64,0,15,79,15,30,35,99],[112,128,64,127,143,79,95,158,164,179,115,179,194,130,145,199,214],[176,192,128,191,207,143,159,222,228,243,179,243,258,195,210,273,279,294,230,294,309,245,260,314,329],[240,256,192,255,271,207,270,286,292,307,301,307,322,259,322,337,343,358,352,358,373,310,373,388,394,409,394,409,424,360,414,429,444]],314,259⟩,⟨17,32,(-32),(-32),[16,33,50,67],[],[[86,4172,4447,4465,4369,4465,4444,4172,0],[45,224,192,223,243,262,233,261,0],[85,1152,885,1150,1072,1149,885,1147,0],[152,56,2,130,132,128,0,18,129]],[[0,4195,4467,4488,4392,4488,4467,4195,18],[0,357,329,357,336,357,329,357,17],[0,1170,1149,1170,1095,1170,1149,1170,17],[149,128,0,128,136,128,0,128,136]],[[0],[86,4172,4447,4465,4369,4465,4444,4172,0],[131,4217,4492,4671,4689,4670,4690,4709,4727,4708,4727,4706,4726,4705,4444,4172,0],[216,4302,5369,5644,5823,5841,5822,5842,5861,5879,5860,5879,5858,5878,5857,5876,5855,5875,5854,5873,5852,5591,5319,4172,0],[368,4454,5521,5796,5975,5993,5974,5994,6013,6031,6012,6031,6010,6030,6009,6028,6008,6027,6006,6025,6005,6007,6003,6005,6001,6004,5983,6002,5981,5720,5448,4301,129]],[[0],[0,4195,4467,4488,4392,4488,4467,4195,18],[0,4195,4552,4824,4845,4824,4845,4824,4845,4824,4845,4824,4845,4824,4552,4212,35],[0,4195,5365,5722,5994,6015,5994,6015,5994,6015,5994,6015,5994,6015,5994,6015,5994,6015,5994,6015,5994,5722,5382,4229,52],[149,4344,5514,5871,6143,6164,6143,6164,6143,6164,6143,6164,6143,6164,6143,6164,6143,6164,6143,6164,6143,6151,6143,6151,6143,6151,6143,6151,6130,5858,5518,4365,188]],6008,6143⟩,⟨18,12,(-32),(-16),[17,35,53],[71],[[80,71,100,148,139,130,57,9,0],[0,727,718,709,700,691,720,768,759],[157,148,75,27,18,9,0,48,77]],[[0,40,88,132,84,128,80,32,13],[120,100,52,4,48,0,44,88,132],[119,71,23,4,19,0,44,92,132]],[[0],[80,71,100,148,139,130,57,9,0],[80,807,798,827,875,866,857,848,839,868,916,907,898,889,816,768,759],[237,964,955,984,1032,1023,1014,1005,996,1025,1073,1064,1055,1046,1037,964,916,964,993,984,975,966,893,845,836]],[[0],[0,40,88,132,84,128,80,32,13],[120,160,208,252,232,248,228,180,133,176,220,264,216,260,212,164,145],[239,279,327,371,351,367,347,299,252,300,344,384,364,380,360,312,268,312,356,396,352,392,344,296,277]],916,252⟩,⟨19,36,(-32),(-32),[18,37,56,75],[],[[85,3723,3843,3795,3822,3795,3843,3723,0],[28,19,7,24,3,0,24,36,19],[85,704,557,699,557,698,557,699,0],[134,147,58,143,72,119,0,85,147]],[[0,3747,3886,3838,3846,3838,3886,3747,18],[27,40,27,0,30,0,27,40,27],[0,722,580,720,580,720,580,722,17],[25,38,25,35,28,35,0,38,25]],[[0],[85,3723,3843,3795,3822,3795,3843,3723,0],[113,3751,3871,3862,3850,3867,3871,3862,3867,3879,3862,3858,3867,3879,3862,3742,19],[198,3836,4455,4575,4566,4570,4571,4575,4566,4571,4583,4569,4578,4571,4583,4566,4578,4565,4577,4566,4578,4561,4441,3742,19],[332,3970,4589,4709,4722,4713,4718,4718,4722,4714,4718,4730,4716,4726,4718,4730,4714,4726,4730,4724,4725,4725,4730,4721,4725,4712,4724,4713,4725,4708,4588,3889,166]],[[0],[0,3747,3886,3838,3846,3838,3886,3747,18],[27,3774,3913,3926,3913,3886,3916,3926,3913,3926,3916,3886,3913,3926,3913,3774,45],[27,3774,4496,4635,4648,4635,4646,4638,4648,4636,4648,4638,4646,4638,4648,4636,4648,4638,4646,4635,4648,4635,4496,3791,62],[52,3799,4521,4660,4673,4686,4673,4684,4676,4686,4674,4686,4676,4684,4676,4686,4674,4686,4676,4684,4676,4686,4674,4686,4676,4684,4673,4686,4673,4660,4521,3816,87]],4714,4674⟩,⟨20,16,(-32),(-18),[19,39],[59,79],[[4096,3136,2304,1600,1024,576,256,64,0],[4096,3136,2304,1600,1024,576,256,64,0]],[[1411,1219,1027,835,643,579,259,67,0],[1411,1344,1024,832,768,576,384,192,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0],[8192,7232,6400,5696,5120,4672,4352,4160,4096,3136,2304,1600,1024,576,256,64,0]],[[0],[1411,1219,1027,835,643,579,259,67,0],[2822,2755,2563,2371,2179,1990,1923,1603,1411,1347,1155,963,771,579,384,192,0]],0,1347⟩,⟨21,24,(-24),(-24),[20,41,62],[],[[437,297,245,42,53,0,199,301,352],[437,341,245,42,53,0,200,301,352],[384,288,192,96,0,51,147,248,299]],[[372,310,130,0,96,34,130,335,389],[337,275,104,8,57,0,96,301,350],[280,329,158,62,0,54,150,354,292]],[[0],[437,297,245,42,53,0,199,301,352],[874,778,682,586,490,437,637,738,789,693,597,394,405,501,602,653,704],[1258,1162,1066,970,874,925,1021,1122,1173,1077,981,885,789,885,986,1037,1088,992,896,800,749,850,901,952,1003]],[[0],[372,310,130,0,96,34,130,335,389],[709,647,585,414,433,372,468,673,726,664,493,397,446,431,636,690,739],[989,1038,976,914,743,763,859,1063,1006,1055,993,822,727,823,1027,1080,1019,1068,897,801,786,990,1044,1093,1031]],789,727⟩,⟨22,20,(-24),(-24),[21,43,65],[],[[318,298,124,44,0,44,124,298,276],[340,296,122,42,22,0,80,254,276],[420,398,224,80,0,80,160,334,378]],[[267,297,123,43,0,43,123,297,246],[297,254,80,0,30,0,80,254,284],[524,494,320,80,0,80,295,482,524]],[[0],[318,298,124,44,0,44,124,298,276],[658,638,594,420,340,384,464,638,616,574,400,320,298,378,552,574,552],[1078,1058,1036,992,818,804,884,1058,1036,1016,972,798,718,798,972,1016,994,952,778,698,712,886,930,952,930]],[[0],[267,297,123,43,0,43,123,297,246],[564,594,551,377,297,340,420,594,551,581,407,327,297,377,551,581,530],[1088,1118,1088,1045,871,864,944,1118,1088,1118,1075,901,822,902,1076,1118,1075,1105,931,851,859,1033,1075,1105,1054]],718,822⟩,⟨23,44,(-24),(-24),[22,45,68],[],[[85,4059,4251,4276,4207,4276,4251,4059,0],[85,1821,1754,1780,1794,1775,1750,1819,0],[85,1040,864,996,901,994,969,1035,0]],[[0,4083,4318,4343,4231,4343,4318,4083,18],[0,1842,1775,1800,1817,1800,1775,1842,17],[0,1058,872,1016,924,1016,882,1058,17]],[[0],[85,4059,4251,4276,4207,4276,4251,4059,0],[170,4144,5880,6072,6097,6031,6097,6072,6056,6070,6095,6026,6095,6070,5878,4059,0],[255,4229,5965,6920,7112,7137,7071,7137,7112,7096,7110,7135,7066,7135,7110,7091,7105,7130,7064,7130,7105,6913,5878,4059,0]],[[0],[0,4083,4318,4343,4231,4343,4318,4083,18],[0,4083,5925,6160,6185,6118,6185,6160,6143,6160,6185,6118,6185,6160,5925,4100,35],[0,4083,5925,6983,7218,7243,7176,7243,7218,7201,7218,7243,7176,7243,7218,7201,7218,7243,7176,7243,7218,6983,5942,4117,52]],7066,7176⟩,⟨24,16,(-24),(-8),[23,47],[71],[[1024,576,256,64,0,64,256,576,1000],[1024,576,256,64,0,64,256,576,1000]],[[0,320,256,192,256,362,554,874,1322],[22,128,64,0,64,256,576,896,1344]],[[0],[1024,576,256,64,0,64,256,576,1000],[2048,1600,1280,1088,1024,1088,1280,1600,2024,1576,1256,1064,1000,1064,1256,1576,2000]],[[0],[0,320,256,192,256,362,554,874,1322],[22,342,448,384,320,384,576,896,1344,1664,1600,1536,1600,1706,1898,2218,2666]],1000,320⟩,⟨25,40,(-24),(-24),[24,49,74],[],[[85,829,682,766,640,765,652,812,0],[230,105,189,42,127,0,160,47,172],[389,263,347,160,0,160,320,206,330]],[[0,835,675,787,663,787,675,835,17],[185,61,160,0,112,0,160,48,160],[320,208,320,160,0,135,295,183,307]],[[0],[85,829,682,766,640,765,652,812,0],[315,1059,934,1018,871,995,882,1042,917,1001,854,939,812,972,859,984,172],[704,1448,1323,1407,1281,1384,1271,1431,1306,1390,1264,1348,1202,1362,1248,1373,1247,1331,1184,1292,1179,1304,1190,1314,502]],[[0],[0,835,675,787,663,787,675,835,17],[185,1020,896,995,848,972,860,1020,896,995,835,947,835,995,883,995,177],[505,1340,1228,1340,1216,1315,1180,1340,1228,1340,1216,1315,1155,1315,1203,1327,1203,1315,1155,1290,1178,1302,1190,1302,484]],1202,1155⟩,⟨26,24,(-24),(-24),[25,51,77],[],[[495,453,165,42,69,0,165,453,376],[448,448,160,64,0,22,118,384,384],[650,672,384,96,0,96,320,608,608]],[[383,384,96,0,1,0,96,384,370],[397,395,110,14,0,14,110,383,384],[671,685,384,96,0,96,384,672,671]],[[0],[495,453,165,42,69,0,165,453,376],[943,943,901,613,517,517,613,901,901,837,549,453,475,571,837,837,760],[1593,1615,1615,1573,1285,1189,1263,1551,1573,1573,1509,1221,1125,1221,1509,1509,1509,1445,1157,1083,1179,1445,1445,1445,1368]],[[0],[383,384,96,0,1,0,96,384,370],[780,781,779,494,398,397,493,781,779,768,480,384,398,494,767,768,754],[1451,1465,1466,1464,1179,1083,1164,1452,1466,1464,1453,1165,1069,1165,1453,1452,1453,1439,1151,1070,1166,1439,1440,1439,1425]],1125,1069⟩,⟨27,36,(-24),(-24),[26,53,80],[],[[210,171,171,27,27,0,144,184,184],[183,183,39,28,0,1,41,185,157],[211,183,67,28,28,0,40,184,185]],[[170,126,112,0,54,9,153,139,192],[116,170,58,44,0,53,38,182,138],[169,125,111,0,53,9,91,138,191]],[[0],[210,171,171,27,27,0,144,184,184],[393,393,354,354,210,211,327,395,367,367,328,212,185,329,369,369,341],[604,604,576,565,537,422,538,606,578,578,550,539,396,540,580,580,552,552,513,397,513,553,554,554,526]],[[0],[170,126,112,0,54,9,153,139,192],[286,340,296,282,170,224,269,352,309,362,250,236,192,335,321,374,330],[455,509,465,451,407,393,438,521,478,531,487,473,362,504,490,543,500,553,441,427,473,526,512,565,521]],396,362⟩,⟨28,24,(-16),(-16),[27,55],[],[[87,183,279,375,0,243,235,100,31],[344,236,140,132,96,0,96,192,288]],[[9,83,214,310,214,199,195,96,0],[310,211,115,111,96,0,96,192,301]],[[0],[87,183,279,375,0,243,235,100,31],[431,527,623,719,611,587,579,471,375,471,567,663,435,531,523,388,319]],[[0],[9,83,214,310,214,199,195,96,0],[319,393,524,620,524,509,505,406,310,406,515,611,515,500,496,397,301]],375,310⟩,⟨29,56,(-16),(-16),[28,57],[],[[0,4902,5126,5350,5318,5350,5126,4902,5126],[0,2294,2070,1846,1878,1846,2070,2294,2518]],[[448,224,448,672,640,672,448,224,0],[672,448,224,0,32,0,224,448,224]],[[0],[0,4902,5126,5350,5318,5350,5126,4902,5126],[0,4902,7196,7420,7644,7612,7644,7420,7196,7420,7644,7868,7836,7868,7644,7420,7644]],[[0],[448,224,448,672,640,672,448,224,0],[1120,896,1120,1344,1312,1344,1120,896,672,896,1120,1088,1120,896,672,448,224]],7196,672⟩,⟨30,16,(-16),(-16),[29],[59],[[4096,3136,2304,1600,1024,576,256,64,0]],[[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],0,0⟩,⟨31,60,(-16),(-16),[30,61],[],[[0,4502,4742,4982,4918,4982,4742,4502,4742],[0,2070,1830,1590,1654,1590,1830,2070,2310]],[[480,240,480,720,656,720,480,240,0],[720,480,240,0,64,0,240,480,240]],[[0],[0,4502,4742,4982,4918,4982,4742,4502,4742],[0,4502,6572,6812,7052,6988,7052,6812,6572,6812,7052,7292,7228,7292,7052,6812,7052]],[[0],[480,240,480,720,656,720,480,240,0],[1200,960,1200,1440,1376,1440,1200,960,720,960,1200,1136,1200,960,720,480,240]],6572,720⟩,⟨32,32,(-16),(-16),[31,63],[],[[254,158,93,15,128,0,87,115,244],[10,138,167,254,126,239,161,96,0]],[[297,206,88,0,128,48,42,106,234],[63,191,255,249,169,297,209,91,0]],[[0],[254,158,93,15,128,0,87,115,244],[264,392,421,508,412,493,415,382,254,382,411,498,370,483,405,340,244]],[[0],[297,206,88,0,128,48,42,106,234],[360,488,552,546,466,594,506,415,297,425,489,483,403,531,443,325,234]],254,297⟩,⟨33,40,(-16),(-16),[32,65],[],[[79,239,399,879,960,800,320,160,0],[960,800,320,160,0,81,241,721,881]],[[0,160,320,800,854,800,320,160,0],[854,694,214,54,0,54,214,694,854]],[[0],[79,239,399,879,960,800,320,160,0],[1039,1199,1359,1839,1920,1760,1600,1120,960,1120,1600,1760,1841,1681,1201,1041,881]],[[0],[0,160,320,800,854,800,320,160,0],[854,1014,1174,1654,1708,1654,1494,1014,854,1014,1494,1654,1708,1654,1174,1014,854]],960,854⟩,⟨34,32,(-16),(-16),[33,67],[],[[41,169,297,169,249,128,256,128,0],[297,169,41,169,48,128,0,128,256]],[[0,128,256,128,178,128,256,128,0],[256,128,0,128,78,128,0,128,256]],[[0],[41,169,297,169,249,128,256,128,0],[338,466,594,466,546,466,553,425,297,425,553,425,505,384,512,384,256]],[[0],[0,128,256,128,178,128,256,128,0],[256,384,512,384,434,384,512,384,256,384,512,384,434,384,512,384,256]],297,256⟩,⟨35,48,(-16),(-16),[34,69],[],[[79,271,201,670,522,628,126,192,0],[670,478,234,42,148,0,192,399,591]],[[0,192,384,608,535,608,384,192,0],[608,416,192,0,73,0,192,416,608]],[[0],[79,271,201,670,522,628,126,192,0],[749,941,871,1340,1192,1298,1106,862,670,862,1069,1261,1113,1219,717,783,591]],[[0],[0,192,384,608,535,608,384,192,0],[608,800,992,1216,1143,1216,1024,800,608,800,1024,1216,1143,1216,992,800,608]],670,608⟩,⟨36,24,(-16),0,[35],[71],[[6144,4704,3456,2400,1536,864,384,96,0]],[[0,96,384,864,1536,2400,3456,4704,6144]],[[0],[6144,4704,3456,2400,1536,864,384,96,0]],[[0],[0,96,384,864,1536,2400,3456,4704,6144]],0,0⟩,⟨37,72,(-16),(-16),[36,73],[],[[0,3638,3926,4025,4054,4023,3926,3638,3926],[0,1398,1110,1013,982,1011,1110,1398,1686]],[[576,288,576,672,704,528,576,288,0],[704,416,128,176,0,32,128,416,128]],[[0],[0,3638,3926,4025,4054,4023,3926,3638,3926],[0,3638,5036,5324,5423,5452,5421,5324,5036,5324,5612,5711,5740,5709,5612,5324,5612]],[[0],[576,288,576,672,704,528,576,288,0],[1280,992,1280,1376,1408,1232,1280,992,704,992,1088,1120,944,992,704,416,128]],5036,704⟩,⟨38,36,(-16),(-16),[37,75],[],[[77,161,305,162,288,144,288,144,0],[305,161,17,161,17,143,0,144,228]],[[13,144,288,144,275,144,288,144,0],[288,144,0,144,13,144,0,144,275]],[[0],[77,161,305,162,288,144,288,144,0],[382,466,610,467,593,466,593,449,305,449,533,432,516,432,516,372,228]],[[0],[13,144,288,144,275,144,288,144,0],[301,432,576,432,563,432,576,432,288,432,563,432,550,432,563,419,275]],305,288⟩,⟨39,48,(-16),(-16),[38,77],[],[[79,271,463,1039,1615,960,384,192,0],[1615,1423,768,192,0,192,768,1344,1536]],[[0,192,384,960,1536,960,384,192,0],[1536,1344,768,192,0,192,768,1344,1536]],[[0],[79,271,463,1039,1615,960,384,192,0],[1694,1886,2078,2654,3230,3038,2383,1807,1615,1807,2383,2959,3151,2496,1920,1728,1536]],[[0],[0,192,384,960,1536,960,384,192,0],[1536,1728,1920,2496,3072,2880,2304,1728,1536,1728,2304,2880,3072,2496,1920,1728,1536]],1615,1536⟩,⟨40,32,(-16),(-2),[39],[79],[[8192,6272,4608,3200,2048,1152,512,128,0]],[[128,0,128,512,1152,2048,3200,4608,6272]],[[0],[8192,6272,4608,3200,2048,1152,512,128,0]],[[0],[128,0,128,512,1152,2048,3200,4608,6272]],0,0⟩]
set_option maxRecDepth 200000 in
private def h1_7_c36_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[(1,3),(4,2),(10,1),(28,0)],[(29,0)],[(11,1),(30,0)],[(5,2),(31,0)],[(0,4),(2,3),(12,1),(32,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,4),(7,2)],[(15,1)],[],[(0,5),(4,3),(8,2),(16,1)],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,5),(10,2),(19,1)],[(3,4)],[(0,6),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,6),(13,2)],[(0,7),(8,3),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(29,1)],[(7,3),(17,2)],[(11,3),(30,1)],[(3,6)],[(5,5),(18,2),(31,1)],[],[],[(1,7),(19,2)]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_c36_ok_s1 : checkS1 h1_7_c36_pins 2 (-1) h1_7_c36_rows1 h1_7_c36_cols1 h1_7_c36_forbMs (List.replicate 81 0) h1_7_c36_bands1 h1_7_c36_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_c36_ok_tot1 : (decide (sumI h1_7_c36_rows1 + sumI h1_7_c36_cols1 + sumElem (fun b => b.mX + b.mY) h1_7_c36_bands1 < 2 * (4 * (298845 + 1)))) = true := by rfl
private theorem h1_7_c36_kill (q : Bij81) (ob : ObeysPins h1_7_c36_pins q.f) (hforb : ∀ i, i < 81 → (nthD h1_7_c36_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298845 + 1) :=
  kill_by_S1 h1_7_c36_ok_s1 (of_decide_eq_true h1_7_c36_ok_tot1) (by decide) q ob hforb

private def h1_7_c48_pins : List (Nat × Nat) := [(35,72),(59,0),(71,8),(79,7)]
private def h1_7_c48_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1813388729421943762059264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h1_7_c48_rows1 : List Int := [0,1280,1747,3027,2147,5907,2227,3792,1559,6454,-5581,12534,-5101,6486,9516,9564,-6867,14713,-5147,11322,9058,6970,-6330,18040,4686,7694,9697,14890,-8748,18036,-7836,13341,9462,6439,11670,93952,-5375,8055,9423,10869,0,19282,0,11418,15880,1242,0,20609,2227,13959,3502,12451,0,19389,6368,18315,5038,-127,0,114944,0,609,15763,13610,6667,19727,0,11065,3930,20637,0,110336,0,3844,16573,13083,6577,20607,0,80200,9739]
private def h1_7_c48_cols1 : List Int := [0,42557,29477,22885,20860,22891,29525,0,0,42547,25171,15283,10173,8659,10173,15283,25191,42572,29515,15283,7277,3653,2592,3653,7277,15283,29598,22891,10173,3653,1296,648,1296,3653,10173,22906,20907,8659,2592,648,0,648,2592,8659,20918,22899,10173,3653,1296,648,1296,3653,10173,22914,29622,15283,7277,3653,2592,3653,7277,15283,29704,42633,25223,15283,10173,8659,10179,15283,25243,42659,0,42736,29656,22919,20933,22925,29704,42653,62529]
set_option maxRecDepth 200000 in
private def h1_7_c48_bands1 : List Band1 := [⟨8,8,(-80),(-50),[7,15,23,31,39,47,55,63],[71,79],[[73,1019,822,1019,1019,1019,822,1019,0],[19,0,49,71,95,95,95,95,95],[1245,1227,1457,521,0,676,1750,1732,1750],[261,186,145,261,0,261,116,186,261],[0,946,1892,1873,2819,3765,5159,6500,6621],[3462,4194,2887,917,0,988,2893,4194,4162],[1541,1290,1541,647,0,652,1541,1315,1541],[66,66,66,66,0,66,34,66,66]],[[10,1096,973,1096,1003,1096,973,1096,0],[123,0,123,123,123,123,56,41,56],[1501,1002,1293,486,0,608,1501,1501,1501],[184,184,184,184,0,184,184,184,184],[3347,3443,2673,952,0,326,1509,1509,413],[3728,3728,2489,800,0,953,3088,960,3728],[1410,1091,1410,587,0,629,1410,1221,1410],[32,32,32,32,0,32,32,32,32]],[[0],[73,1019,822,1019,1019,1019,822,1019,0],[92,1038,1019,1068,1090,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,1114,95],[1337,2283,2265,2495,2476,2525,2547,2788,2770,2818,2840,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,2864,1845],[1598,2544,2526,2756,2737,2786,2808,3049,3031,3079,3101,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,3125,2106],[1598,2544,3490,4436,4418,5363,6757,8098,9044,9165,9256,9377,9358,9407,9549,9670,9652,9700,9722,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,9746,8727],[5060,6006,6952,7898,8630,8825,10219,11560,12506,13238,13359,13450,13571,13552,13601,13743,13864,13846,13894,13916,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13940,13908,12889],[6601,7547,8493,9439,10171,10366,11760,13101,14047,14779,14900,14991,15112,15093,15142,15284,15405,15387,15435,15457,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15481,15449,14430],[6667,7613,8559,9505,10237,10432,11826,13167,14113,14845,14966,15057,15178,15178,15208,15350,15471,15471,15501,15523,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15547,15515,14496]],[[0],[10,1096,973,1096,1003,1096,973,1096,0],[133,1219,1096,1219,1219,1219,1219,1219,1219,1219,1219,1219,1219,1152,1137,1152,56],[1634,2720,2597,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2720,2653,2653,2653,1557],[1818,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2904,2837,2837,2837,1741],[5165,6251,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6347,6280,6280,6280,5510,4414,4413,4346,4346,4346,3250,2154],[8893,9979,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10075,10008,10008,10008,9238,8142,8141,8074,8074,8074,6978,5882],[10303,11389,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11485,11418,11418,11418,10648,9552,9551,9484,9484,9484,8388,7292],[10335,11421,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11517,11450,11450,11450,10680,9584,9583,9516,9516,9516,8420,7324]],15547,11517⟩,⟨9,12,(-56),(-56),[8,17,26,44,53,62,80],[71,35],[[73,1696,1640,1713,1716,1713,1640,1691,0],[91,34,68,26,23,26,23,12,0],[180,123,157,146,135,124,0,81,90],[679,576,656,377,0,408,611,600,589],[2080,2069,1843,678,0,665,1857,2001,1990],[462,338,440,244,0,274,372,324,372],[138,42,116,104,93,82,34,0,48]],[[11,1675,1621,1698,1701,1692,1621,1675,0],[67,12,50,30,22,25,16,8,0],[143,70,8,95,110,101,14,0,76],[655,489,639,398,0,407,605,469,588],[2052,2021,1862,648,0,654,1751,1994,1985],[399,42,382,246,0,240,349,38,332],[143,95,47,95,110,101,53,0,76]],[[0],[73,1696,1640,1713,1716,1713,1640,1691,0],[164,1787,1731,1804,1807,1804,1784,1782,1739,1759,1739,1736,1725,1714,1703,1691,0],[344,1967,1911,1984,1987,1984,1964,1962,1950,1939,1928,1917,1906,1894,1883,1872,1860,1849,1838,1827,1815,1804,1793,1781,90],[1023,2646,2590,2663,2666,2663,2643,2641,2629,2618,2607,2596,2585,2573,2562,2551,2539,2528,2517,2506,2495,2483,2472,2461,2449,2438,2427,2416,2404,2393,2382,2370,679],[3103,4726,4715,4743,4746,4743,4732,4721,4710,4698,4687,4676,4665,4654,4642,4631,4620,4608,4597,4586,4575,4564,4552,4541,4530,4518,4507,4496,4485,4473,4462,4451,4439,4428,4417,4406,4394,4383,4372,4360,2669],[3565,5188,5177,5205,5208,5205,5194,5183,5172,5161,5150,5138,5127,5116,5105,5094,5082,5071,5060,5048,5037,5026,5015,5004,4992,4981,4970,4958,4947,4936,4925,4913,4902,4891,4879,4868,4857,4846,4834,4823,4812,4800,4789,4778,4766,4755,4744,4732,3041],[3703,5326,5315,5343,5346,5343,5332,5321,5310,5299,5288,5277,5266,5254,5243,5232,5221,5210,5198,5187,5176,5164,5153,5142,5131,5120,5108,5097,5086,5074,5063,5052,5041,5029,5018,5007,4995,4984,4973,4962,4950,4939,4928,4916,4905,4894,4882,4871,4860,4848,4837,4826,4814,4803,4792,4780,3089]],[[0],[11,1675,1621,1698,1701,1692,1621,1675,0],[78,1742,1688,1765,1768,1759,1751,1742,1723,1726,1717,1709,1701,1692,1683,1675,0],[221,1885,1831,1908,1911,1902,1894,1885,1878,1869,1861,1852,1844,1836,1827,1819,1811,1802,1793,1785,1777,1768,1759,1751,76],[876,2540,2486,2563,2566,2557,2550,2541,2533,2524,2517,2508,2500,2491,2483,2475,2466,2458,2450,2441,2432,2424,2416,2407,2399,2390,2382,2373,2365,2356,2347,2339,664],[2928,4592,4561,4615,4618,4609,4602,4593,4585,4576,4569,4560,4552,4544,4535,4527,4518,4511,4502,4494,4485,4477,4469,4460,4452,4444,4435,4426,4418,4410,4401,4393,4384,4376,4367,4359,4350,4341,4333,4324,2649],[3327,4991,4960,5014,5017,5008,5001,4992,4984,4975,4968,4959,4951,4943,4934,4926,4918,4910,4901,4893,4884,4876,4868,4860,4851,4843,4834,4826,4818,4809,4801,4793,4784,4776,4767,4759,4750,4742,4733,4725,4716,4708,4699,4691,4682,4673,4665,4656,2981],[3470,5134,5103,5157,5160,5151,5144,5135,5127,5118,5111,5102,5094,5086,5078,5069,5061,5053,5044,5036,5028,5020,5011,5003,4994,4986,4978,4970,4961,4953,4944,4936,4928,4919,4911,4903,4894,4886,4877,4869,4860,4852,4843,4835,4826,4818,4809,4801,4792,4784,4775,4767,4758,4749,4741,4732,3057]],5086,4961⟩,⟨10,8,(-64),(-50),[9,19,29,39,49,69],[59,79],[[73,426,432,393,415,333,432,426,0],[0,352,1436,1896,2249,2912,3378,3372,3394],[862,1524,1271,234,0,1211,3056,4350,4372],[0,1866,2007,2099,1976,3270,4778,5441,5473],[275,281,199,335,0,344,113,319,329],[3579,3547,2635,932,0,932,2538,3582,3633]],[[0,400,406,379,389,395,406,400,2],[0,189,589,988,576,1088,1565,1552,1581],[1012,1412,1278,209,0,1206,2832,4122,4132],[1427,1459,1061,663,265,259,0,276,270],[253,259,197,301,0,301,160,296,307],[3555,3544,2611,876,0,876,2569,3513,3609]],[[0],[73,426,432,393,415,333,432,426,0],[73,426,1509,1969,2322,2985,3451,3804,3810,3820,3826,3787,3810,3804,3826,3820,3394],[935,1597,2371,3033,3493,3847,4509,4975,5328,5859,6319,6672,7335,7801,8154,8176,8182,8192,8198,8160,8182,8176,8198,8192,7766],[935,2801,3463,4237,4899,5359,5713,6376,7149,7812,8474,8934,9288,9950,10416,10769,11300,11760,12113,12776,13242,13595,13627,13649,13655,13665,13671,13633,13655,13649,13671,13665,13239],[1210,3076,3738,4512,5174,5634,5988,6651,7424,8087,8749,9209,9563,10225,10691,11044,11575,12035,12388,13051,13517,13870,13902,13924,13930,13962,13984,13990,14000,14006,14009,14015,13984,14006,14000,14015,14009,13990,14000,13994,13568],[4789,6655,7317,8091,8753,9213,9567,10230,11003,11666,12328,12788,13142,13804,14270,14623,15154,15614,15967,16630,17096,17449,17481,17503,17509,17541,17563,17569,17579,17585,17588,17594,17563,17595,17617,17623,17633,17639,17642,17648,17617,17639,17633,17648,17642,17623,17633,17627,17201]],[[0],[0,400,406,379,389,395,406,400,2],[0,400,589,989,1388,1394,1565,1965,1971,1981,1987,1960,1971,1976,1987,1981,1583],[1012,1412,1812,2001,2401,2800,2832,4122,4522,4711,5111,5510,5520,5687,6087,6097,6103,6113,6119,6093,6103,6109,6119,6113,5715],[2439,2839,3239,3428,3828,4227,4259,5549,5949,6138,6538,6937,6969,7114,7514,7546,7556,7562,7572,7578,7552,7562,7568,7578,7572,7174,6776,6379,6385,6395,6389,6383,5985],[2692,3092,3492,3681,4081,4480,4512,5802,6202,6391,6791,7190,7222,7367,7767,7799,7809,7815,7847,7857,7863,7873,7879,7873,7879,7869,7879,7885,7879,7873,7875,7885,7879,7481,7083,6690,6692,6702,6696,6690,6292],[6247,6647,7047,7236,7636,8035,8067,9357,9757,9946,10346,10745,10777,10922,11322,11354,11364,11370,11402,11412,11418,11428,11434,11428,11434,11424,11456,11466,11472,11482,11488,11482,11488,11478,11488,11494,11488,11482,11484,11494,11488,11090,10692,10299,10301,10311,10305,10299,9901]],17563,11424⟩,⟨11,20,(-56),(-56),[10,21,32,43,54,65,76],[],[[73,3818,3992,3992,3992,3992,3992,3818,0],[64,237,237,123,237,123,237,237,0],[0,140,87,108,16,140,140,140,18],[539,444,98,539,443,539,0,400,539],[73,490,490,440,235,440,490,490,0],[1698,1698,1649,501,0,532,1618,1698,1698],[72,362,362,263,282,263,362,362,0]],[[10,3803,3976,3976,3976,3976,3976,3803,0],[0,173,173,59,173,59,173,173,0],[0,116,96,102,7,116,116,116,5],[451,217,42,451,378,451,0,203,451],[11,219,219,169,219,169,219,219,0],[1635,1635,1635,490,0,484,1622,1635,1635],[10,347,347,267,267,267,347,347,0]],[[0],[73,3818,3992,3992,3992,3992,3992,3818,0],[137,3882,4056,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4055,3818,0],[137,3882,4056,4229,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4369,4247,4073,3836,18],[676,4421,4595,4768,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4908,4786,4612,4375,557],[749,4494,4911,5085,5258,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5398,5276,5102,4865,4375,557],[2447,6192,6609,6783,6956,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,7096,6974,6800,6563,6073,2255],[2519,6264,6681,6971,7145,7318,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7458,7336,7162,6925,6563,6073,2255]],[[0],[10,3803,3976,3976,3976,3976,3976,3803,0],[10,3803,3976,4149,4149,4149,4149,4149,4149,4149,4149,4149,4149,4149,3976,3803,0],[10,3803,3976,4149,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4265,4154,3981,3808,5],[461,4254,4427,4600,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4716,4605,4432,4259,456],[472,4265,4473,4646,4819,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4935,4824,4651,4478,4259,456],[2107,5900,6108,6281,6454,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6570,6459,6286,6113,5894,2091],[2117,5910,6247,6455,6628,6801,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6917,6806,6633,6460,6241,5894,2091]],7458,6917⟩,⟨12,8,(-32),(-32),[11,23,47],[59,71,35],[[342,279,106,438,306,430,0,227,195],[276,212,116,41,9,32,0,32,128],[243,136,40,8,32,0,32,128,52]],[[815,399,47,393,259,387,0,157,163],[1664,1248,896,608,384,224,128,19,0],[1664,1568,1152,800,512,288,128,32,0]],[[0],[342,279,106,438,306,430,0,227,195],[618,555,491,714,650,706,642,546,471,439,470,566,462,558,259,355,323],[861,798,734,957,893,949,885,789,714,746,842,809,834,801,694,599,567,598,694,618,686,610,483,451,375]],[[0],[815,399,47,393,259,387,0,157,163],[2479,2063,1711,2057,1923,2051,1664,1821,1827,1411,1059,771,547,387,291,182,163],[4143,4047,3631,3721,3625,3715,3619,3485,3491,3395,2979,2627,2339,2115,1955,1859,1827,1731,1315,963,675,451,291,195,163]],567,1827⟩,⟨13,24,(-48),(-48),[12,25,38,51,64,77],[],[[73,3707,3816,3768,3768,3768,3816,3707,0],[172,172,172,8,172,0,172,172,143],[749,797,581,576,0,620,527,797,729],[548,52,292,548,405,548,186,0,548],[73,288,288,190,192,192,288,288,0],[1937,1937,1649,580,0,572,1649,1937,1937]],[[10,3691,3800,3752,3752,3752,3800,3691,0],[140,167,167,6,167,0,167,167,146],[826,874,695,630,0,644,667,874,764],[274,274,43,274,155,274,0,274,274],[10,331,331,235,177,235,331,331,0],[1895,1895,1655,570,0,564,1607,1895,1895]],[[0],[73,3707,3816,3768,3768,3768,3816,3707,0],[245,3879,3988,3988,3988,3940,3988,3988,3988,3988,3988,3940,3988,3988,3959,3850,143],[994,4628,4737,4785,4785,4785,4737,4785,4785,4785,4785,4785,4737,4785,4785,4785,4785,4785,4737,4785,4785,4756,4688,4579,872],[1542,5176,5285,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5333,5304,5333,5333,5304,5236,5127,1420],[1615,5249,5464,5573,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5621,5592,5524,5415,5127,1420],[3552,7186,7401,7510,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7558,7529,7461,7352,7064,3357]],[[0],[10,3691,3800,3752,3752,3752,3800,3691,0],[150,3831,3940,3967,3967,3919,3967,3967,3967,3967,3967,3919,3967,3967,3946,3837,146],[976,4657,4766,4814,4841,4841,4793,4841,4841,4841,4841,4841,4793,4841,4841,4841,4841,4841,4793,4841,4841,4820,4711,4601,910],[1250,4931,5040,5088,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5115,5094,4985,4875,1184],[1260,4941,5262,5371,5419,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5446,5425,5316,5206,4875,1184],[3155,6836,7157,7266,7314,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7341,7320,7211,7101,6770,3079]],7558,7341⟩,⟨14,12,(-40),(-40),[13,27,41,55,69],[],[[73,437,416,317,373,317,416,437,0],[119,9,77,21,0,21,71,61,77],[2132,2147,1954,717,0,719,1882,2094,2126],[85,64,43,21,0,16,37,52,43],[417,432,192,48,0,48,192,363,411]],[[10,384,363,265,358,265,363,384,0],[108,59,103,0,56,37,98,82,103],[2136,2115,1972,729,0,718,1919,2110,2126],[101,80,96,48,0,43,91,75,96],[389,373,192,48,0,48,192,336,384]],[[0],[73,437,416,317,373,317,416,437,0],[192,556,535,514,493,437,535,556,498,514,493,437,487,508,498,514,77],[2324,2688,2703,2682,2661,2640,2667,2688,2703,2682,2661,2640,2619,2640,2661,2682,2661,2640,2619,2581,2613,2634,2624,2640,2203],[2409,2773,2788,2767,2746,2725,2752,2773,2788,2767,2746,2725,2704,2725,2746,2767,2746,2725,2704,2683,2698,2719,2734,2725,2704,2683,2662,2671,2686,2677,2692,2683,2246],[2826,3190,3205,3220,3199,3178,3169,3190,3205,3220,3199,3178,3157,3142,3163,3184,3199,3178,3157,3136,3115,3136,3157,3178,3157,3136,3115,3094,3109,3130,3145,3136,3115,3094,3073,3082,3097,3088,3103,3094,2657]],[[0],[10,384,363,265,358,265,363,384,0],[118,492,471,487,466,440,471,492,466,487,466,440,461,482,466,487,103],[2254,2628,2607,2623,2602,2581,2607,2628,2607,2623,2602,2613,2597,2618,2602,2623,2602,2613,2592,2571,2592,2608,2597,2613,2229],[2355,2729,2708,2724,2703,2719,2708,2729,2708,2724,2703,2719,2698,2719,2703,2724,2703,2719,2698,2709,2693,2714,2698,2719,2698,2709,2688,2699,2688,2704,2693,2709,2325],[2744,3118,3102,3113,3097,3108,3097,3118,3102,3113,3097,3108,3092,3108,3092,3113,3097,3108,3092,3103,3082,3103,3087,3108,3092,3103,3082,3093,3077,3098,3082,3103,3082,3093,3072,3083,3072,3088,3077,3093,2709]],3115,3082⟩,⟨15,16,(-40),(-40),[14,29,44,74],[59],[[136,76,38,11,75,15,38,0,64],[0,308,247,209,182,246,403,467,407],[138,77,100,40,60,0,39,1,49],[608,460,568,245,0,305,534,496,519]],[[95,20,58,6,80,0,58,20,84],[0,502,428,466,414,488,874,948,893],[74,0,69,14,55,0,55,0,59],[448,340,434,246,0,246,438,383,433]],[[0],[136,76,38,11,75,15,38,0,64],[136,444,384,346,319,383,539,603,543,505,478,542,482,505,467,531,471],[274,582,522,544,484,521,677,741,681,703,643,680,620,643,605,669,609,631,571,591,531,570,532,580,520],[882,1190,1130,1152,1092,1129,1285,1349,1289,1311,1251,1288,1228,1275,1237,1277,1217,1239,1179,1199,1139,1203,1165,1188,1128,1150,1090,1110,1066,1114,1076,1099,1039]],[[0],[95,20,58,6,80,0,58,20,84],[95,597,523,561,509,583,969,1043,988,1006,954,1028,973,1006,968,1032,977],[169,671,597,666,611,657,1043,1117,1062,1112,1057,1102,1047,1098,1043,1106,1051,1101,1046,1087,1032,1087,1032,1091,1036],[617,1119,1045,1114,1059,1105,1491,1565,1510,1560,1505,1550,1495,1555,1500,1554,1499,1549,1494,1536,1481,1544,1489,1539,1484,1534,1479,1525,1470,1529,1474,1524,1469]],1139,1481⟩,⟨16,16,(-40),(-26),[15,31,47,63],[79],[[179,94,109,103,134,70,64,0,31],[173,109,103,134,70,64,0,31,25],[148,142,136,109,103,39,33,64,0],[173,109,103,134,70,64,0,31,25]],[[26,59,0,45,103,39,68,19,83],[64,0,39,103,44,77,18,77,121],[205,141,180,121,179,218,0,198,262],[64,0,39,103,39,77,18,76,121]],[[0],[179,94,109,103,134,70,64,0,31],[352,288,282,313,307,243,237,268,204,198,134,165,159,95,89,62,56],[500,494,488,461,455,449,443,416,410,404,377,371,307,301,332,268,262,198,229,223,159,153,126,120,56],[673,667,661,634,628,622,616,589,583,577,550,544,538,511,505,441,435,466,402,396,332,363,357,293,287,260,254,248,184,178,151,145,81]],[[0],[26,59,0,45,103,39,68,19,83],[90,123,65,129,167,103,148,206,147,180,122,186,224,160,189,160,204],[295,328,270,334,372,309,353,411,352,386,327,391,429,366,410,468,409,442,384,448,486,422,451,422,466],[359,392,334,398,436,373,437,475,416,456,514,455,493,430,494,532,473,513,571,512,550,487,551,589,530,563,525,569,607,543,572,543,587]],332,430⟩,⟨17,32,(-32),(-32),[16,33,50,67],[],[[72,4154,4519,4519,4511,4519,4519,4154,0],[67,227,218,218,226,226,197,226,0],[73,1131,1102,1130,1053,1130,1102,1130,0],[128,128,0,128,99,128,0,64,99]],[[10,4139,4495,4495,4495,4495,4495,4139,0],[10,240,240,240,240,240,216,240,0],[10,1115,856,1115,1038,1115,856,1115,0],[296,221,0,296,281,296,168,180,281]],[[0],[72,4154,4519,4519,4511,4519,4519,4154,0],[139,4221,4586,4746,4746,4738,4746,4746,4745,4745,4745,4745,4745,4745,4519,4154,0],[212,4294,5352,5717,5877,5877,5876,5877,5877,5876,5876,5876,5876,5876,5876,5875,5875,5875,5875,5875,5875,5649,5284,4154,0],[340,4422,5480,5845,6005,6005,6005,6005,6005,6005,6005,6005,6005,6005,6004,6004,6004,6004,6004,6004,6003,6003,6003,6003,6003,6003,5974,5974,5974,5748,5383,4253,99]],[[0],[10,4139,4495,4495,4495,4495,4495,4139,0],[20,4149,4505,4735,4735,4735,4735,4735,4735,4735,4735,4735,4735,4735,4495,4139,0],[30,4159,5264,5620,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5850,5610,5254,4139,0],[326,4455,5560,5916,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6146,6131,6131,6131,5891,5535,4420,281]],6004,6146⟩,⟨18,12,(-16),(-16),[17,53],[71,35],[[134,154,202,241,0,232,141,93,45],[196,148,57,9,48,0,39,87,107]],[[76,124,176,237,0,237,162,108,60],[177,123,48,0,48,0,48,109,161]],[[0],[134,154,202,241,0,232,141,93,45],[330,350,398,437,389,428,380,289,241,289,328,348,319,339,248,200,152]],[[0],[76,124,176,237,0,237,162,108,60],[253,301,353,414,360,414,360,285,237,285,346,398,346,398,323,269,221]],241,237⟩,⟨19,36,(-32),(-32),[18,37,56,75],[],[[72,3706,3837,3789,3814,3789,3837,3706,0],[29,0,5,0,21,0,21,22,21],[73,683,541,682,541,683,541,682,0],[129,130,91,123,102,122,0,100,151]],[[10,3691,3825,3777,3800,3777,3825,3691,0],[25,26,25,0,25,0,25,26,25],[10,667,525,667,526,667,525,667,0],[48,49,48,49,48,49,0,29,48]],[[0],[72,3706,3837,3789,3814,3789,3837,3706,0],[101,3735,3866,3837,3843,3837,3866,3837,3858,3859,3858,3837,3858,3859,3858,3727,21],[174,3808,4418,4549,4520,4548,4520,4549,4520,4548,4542,4549,4541,4548,4542,4541,4541,4541,4542,4541,4541,4540,4409,3727,21],[303,3937,4547,4678,4679,4677,4678,4678,4679,4677,4678,4700,4679,4699,4678,4700,4671,4699,4693,4700,4692,4699,4693,4692,4692,4692,4693,4692,4692,4691,4560,3878,172]],[[0],[10,3691,3825,3777,3800,3777,3825,3691,0],[35,3716,3850,3851,3850,3826,3850,3851,3850,3851,3850,3826,3850,3851,3850,3716,25],[45,3726,4383,4517,4518,4517,4518,4517,4518,4517,4518,4517,4518,4517,4518,4517,4518,4517,4518,4517,4518,4517,4383,3716,25],[93,3774,4431,4565,4566,4567,4566,4567,4566,4567,4566,4567,4566,4567,4566,4567,4566,4567,4566,4567,4566,4567,4566,4567,4566,4567,4566,4565,4566,4565,4431,3764,73]],4671,4566⟩,⟨20,16,(-32),(-18),[19,39],[59,79],[[4096,3136,2304,1600,1024,576,256,64,0],[4096,3136,2304,1600,1024,576,256,64,0]],[[1664,1472,1280,681,768,576,256,64,0],[1664,1600,1280,1088,896,576,384,192,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0],[8192,7232,6400,5696,5120,4672,4352,4160,4096,3136,2304,1600,1024,576,256,64,0]],[[0],[1664,1472,1280,681,768,576,256,64,0],[3328,3264,3072,2880,2560,2368,2176,1856,1664,1600,1280,1088,896,576,384,192,0]],0,1600⟩,⟨21,24,(-24),(-24),[20,41,62],[],[[322,166,74,27,68,0,96,192,249],[322,226,130,10,51,0,96,192,233],[270,288,192,96,0,57,153,249,181]],[[303,233,141,6,96,0,141,237,293],[263,193,96,0,51,5,101,197,248],[252,303,206,96,0,96,192,288,237]],[[0],[322,166,74,27,68,0,96,192,249],[644,548,452,349,390,322,418,514,571,475,379,260,301,288,384,441,482],[914,932,836,740,660,701,797,893,841,859,763,667,571,667,763,820,752,770,674,578,537,633,690,731,663]],[[0],[303,233,141,6,96,0,141,237,293],[566,496,426,334,359,308,404,500,556,486,389,293,344,338,434,490,541],[818,869,799,729,637,662,758,854,808,859,789,692,596,692,788,844,793,844,747,637,626,722,778,829,778]],571,596⟩,⟨22,20,(-24),(-24),[21,43,65],[],[[222,217,137,57,0,57,137,217,213],[199,168,88,8,4,0,80,160,164],[404,400,320,80,0,80,285,365,395]],[[175,184,104,24,0,24,104,184,169],[190,166,86,6,15,0,80,160,175],[415,400,320,80,0,80,305,385,409]],[[0],[222,217,137,57,0,57,137,217,213],[421,416,385,305,226,256,336,416,412,381,301,221,217,297,377,381,377],[825,821,816,785,705,660,740,820,816,812,781,701,621,701,781,811,807,777,697,616,662,742,772,776,772]],[[0],[175,184,104,24,0,24,104,184,169],[365,374,350,270,190,214,294,374,359,359,279,199,184,264,344,359,344],[780,789,774,750,670,629,709,789,774,783,759,679,599,679,759,783,768,768,688,608,649,729,753,768,753]],621,599⟩,⟨23,44,(-24),(-24),[22,45,68],[],[[73,4042,4273,4299,4229,4299,4273,4042,0],[73,1802,1732,1758,1777,1758,1732,1802,0],[73,1019,843,974,881,974,842,1018,0]],[[10,4027,4258,4284,4214,4284,4258,4027,0],[10,1787,1717,1743,1761,1743,1717,1787,0],[10,1003,827,959,865,959,827,1003,0]],[[0],[73,4042,4273,4299,4229,4299,4273,4042,0],[146,4115,5844,6075,6101,6031,6101,6076,6057,6076,6101,6031,6101,6075,5844,4042,0],[219,4188,5917,6863,7094,7120,7050,7120,7095,7076,7095,7120,7050,7120,7094,7075,7094,7119,7049,7119,7093,6862,5844,4042,0]],[[0],[10,4027,4258,4284,4214,4284,4258,4027,0],[20,4037,5814,6045,6071,6001,6071,6045,6027,6045,6071,6001,6071,6045,5814,4027,0],[30,4047,5824,6817,7048,7074,7004,7074,7048,7030,7048,7074,7004,7074,7048,7030,7048,7074,7004,7074,7048,6817,5814,4027,0]],7050,7004⟩,⟨24,16,(-24),(-8),[23,47],[71],[[1115,667,347,155,64,0,64,256,576],[1024,576,256,64,0,64,256,576,485]],[[0,320,301,237,301,493,813,1133,1581],[0,320,256,237,301,493,813,1133,1581]],[[0],[1115,667,347,155,64,0,64,256,576],[2139,1691,1371,1179,1115,1179,1371,1691,1600,1152,832,640,576,640,832,1152,1061]],[[0],[0,320,301,237,301,493,813,1133,1581],[0,320,640,621,557,621,813,1133,1581,1901,1882,1818,1882,2074,2394,2714,3162]],576,557⟩,⟨25,40,(-24),(-24),[24,49,74],[],[[73,814,654,762,636,762,638,795,0],[247,123,177,17,125,0,157,33,158],[338,212,320,160,0,91,247,124,247]],[[11,797,637,746,621,741,619,779,0],[218,97,166,6,116,0,154,39,149],[416,301,411,160,0,160,359,238,349]],[[0],[73,814,654,762,636,762,638,795,0],[320,1061,937,1009,885,1009,885,1042,918,972,812,920,795,952,828,953,158],[658,1399,1275,1381,1257,1347,1223,1380,1256,1362,1238,1292,1133,1290,1166,1291,1165,1273,1113,1199,1076,1200,1077,1200,405]],[[0],[11,797,637,746,621,741,619,779,0],[229,1015,894,964,843,959,838,997,876,946,786,895,780,933,818,928,149],[645,1431,1316,1426,1305,1375,1260,1413,1298,1408,1287,1357,1197,1356,1235,1346,1229,1339,1139,1292,1177,1287,1167,1277,498]],1133,1197⟩,⟨26,24,(-24),(-24),[25,51,77],[],[[419,397,109,13,0,13,109,397,376],[419,397,109,22,0,13,109,397,384],[756,769,384,96,0,96,330,734,747]],[[399,391,103,7,0,7,103,391,383],[399,391,103,8,0,2,98,386,384],[746,748,384,96,0,96,384,733,740]],[[0],[419,397,109,13,0,13,109,397,376],[838,816,794,506,419,432,528,816,803,781,493,398,410,506,794,781,760],[1594,1607,1585,1563,1275,1188,1284,1572,1585,1572,1550,1262,1167,1262,1550,1563,1550,1529,1240,1145,1240,1528,1541,1528,1507]],[[0],[399,391,103,7,0,7,103,391,383],[798,790,782,494,399,406,502,790,783,775,487,391,393,489,777,775,767],[1544,1546,1538,1530,1242,1152,1248,1536,1538,1531,1523,1235,1139,1235,1523,1530,1523,1515,1227,1131,1222,1510,1517,1515,1507]],1167,1139⟩,⟨27,36,(-24),(-24),[26,53,80],[],[[181,144,0,28,79,42,158,186,236],[102,153,181,37,0,51,79,195,158],[180,144,0,28,78,42,81,185,236]],[[144,66,18,12,77,0,12,135,201],[67,132,126,78,0,66,189,202,124],[144,41,18,12,78,0,12,136,201]],[[0],[181,144,0,28,79,42,158,186,236],[283,334,362,325,181,232,260,376,339,389,417,274,237,353,381,431,394],[463,514,542,506,469,412,440,556,520,570,598,561,418,533,561,612,575,625,653,510,538,589,617,667,630]],[[0],[144,66,18,12,77,0,12,135,201],[211,276,270,222,144,210,333,346,268,333,327,279,202,324,390,403,325],[355,420,414,366,289,354,477,490,412,477,471,424,346,469,534,547,469,534,528,481,460,526,591,604,526]],418,346⟩,⟨28,24,(-16),(-16),[27,55],[],[[137,197,293,297,58,288,192,96,0],[297,201,105,9,96,0,4,100,160]],[[77,138,234,330,13,287,191,96,0],[330,234,139,43,96,0,96,192,253]],[[0],[137,197,293,297,58,288,192,96,0],[434,494,590,594,498,585,489,393,297,393,453,457,388,448,352,256,160]],[[0],[77,138,234,330,13,287,191,96,0],[407,468,564,660,564,617,521,426,330,426,522,583,479,540,444,349,253]],297,330⟩,⟨29,56,(-16),(-16),[28,57],[],[[72,4965,5189,5413,5378,5413,5189,4965,0],[0,2289,2065,1841,1876,1841,2065,2289,2513]],[[0,4939,5163,5387,5352,5387,5163,4939,5163],[0,2337,2113,1889,1924,1889,2113,2337,2561]],[[0],[72,4965,5189,5413,5378,5413,5189,4965,0],[72,4965,7254,7478,7702,7667,7702,7478,7254,7478,7702,7926,7891,7926,7702,7478,2513]],[[0],[0,4939,5163,5387,5352,5387,5163,4939,5163],[0,4939,7276,7500,7724,7689,7724,7500,7276,7500,7724,7948,7913,7948,7724,7500,7724]],7254,7276⟩,⟨30,16,(-16),(-16),[29],[59],[[4096,3136,2304,1600,1024,576,256,64,0]],[[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],0,0⟩,⟨31,60,(-16),(-16),[30,61],[],[[72,4565,4805,5045,4978,5045,4805,4565,0],[0,2065,1825,1585,1652,1585,1825,2065,2305]],[[0,4539,4779,5019,4952,5019,4779,4539,4779],[0,2113,1873,1633,1700,1633,1873,2113,2353]],[[0],[72,4565,4805,5045,4978,5045,4805,4565,0],[72,4565,6630,6870,7110,7043,7110,6870,6630,6870,7110,7350,7283,7350,7110,6870,2305]],[[0],[0,4539,4779,5019,4952,5019,4779,4539,4779],[0,4539,6652,6892,7132,7065,7132,6892,6652,6892,7132,7372,7305,7372,7132,6892,7132]],6630,6652⟩,⟨32,32,(-16),(-16),[31,63],[],[[0,128,256,182,310,243,282,154,114],[196,156,25,67,0,128,54,182,310]],[[72,193,205,182,265,201,178,97,0],[265,168,87,64,0,83,60,72,193]],[[0],[0,128,256,182,310,243,282,154,114],[196,324,452,412,506,466,478,438,310,438,566,492,620,553,592,464,424]],[[0],[72,193,205,182,265,201,178,97,0],[337,458,470,447,530,466,443,362,265,386,398,375,458,394,371,290,193]],310,265⟩,⟨33,40,(-16),(-16),[32,65],[],[[52,212,372,841,960,800,320,160,0],[960,800,320,160,0,119,279,748,908]],[[20,180,340,820,980,800,320,160,0],[980,820,340,160,0,160,320,800,960]],[[0],[52,212,372,841,960,800,320,160,0],[1012,1172,1332,1801,1920,1760,1600,1120,960,1120,1589,1749,1868,1708,1228,1068,908]],[[0],[20,180,340,820,980,800,320,160,0],[1000,1160,1320,1800,1960,1800,1620,1140,980,1140,1620,1780,1940,1760,1280,1120,960]],960,980⟩,⟨34,32,(-16),(-16),[33,67],[],[[6,134,262,163,194,155,283,128,0],[283,128,0,128,89,120,21,149,277]],[[0,128,256,155,166,149,277,128,0],[445,296,168,296,279,290,0,317,445]],[[0],[6,134,262,163,194,155,283,128,0],[289,417,545,446,477,438,566,411,283,411,539,440,471,432,560,405,277]],[[0],[0,128,256,155,166,149,277,128,0],[445,573,701,600,611,594,722,573,445,573,701,600,611,594,722,573,445]],283,445⟩,⟨35,48,(-16),(-16),[34,69],[],[[52,244,436,650,565,641,130,192,0],[650,458,201,9,85,0,192,406,598]],[[20,212,404,636,570,630,384,192,0],[636,444,198,6,66,0,192,424,616]],[[0],[52,244,436,650,565,641,130,192,0],[702,894,1086,1300,1215,1291,1099,842,650,842,1056,1248,1163,1239,728,790,598]],[[0],[20,212,404,636,570,630,384,192,0],[656,848,1040,1272,1206,1266,1074,828,636,828,1060,1252,1186,1246,1000,808,616]],650,636⟩,⟨37,72,(-16),(-16),[36,73],[],[[0,3634,3922,4023,4052,4023,3922,3634,3922],[0,1393,1105,1004,975,1004,1105,1393,1681]],[[0,3681,3969,4070,4100,4070,3969,3681,3393],[707,419,131,30,0,30,126,419,707]],[[0],[0,3634,3922,4023,4052,4023,3922,3634,3922],[0,3634,5027,5315,5416,5445,5416,5315,5027,5315,5603,5704,5733,5704,5603,5315,5603]],[[0],[0,3681,3969,4070,4100,4070,3969,3681,3393],[707,4388,4676,4777,4807,4777,4676,4388,4100,4388,4676,4777,4807,4777,4676,4388,4100]],5027,4100⟩,⟨38,36,(-16),(-16),[37,75],[],[[65,166,303,159,295,151,288,144,0],[303,159,15,152,8,144,0,137,238]],[[15,144,288,150,279,144,288,144,0],[288,144,0,144,9,138,0,144,273]],[[0],[65,166,303,159,295,151,288,144,0],[368,469,606,462,598,455,591,447,303,440,541,432,533,425,526,382,238]],[[0],[15,144,288,150,279,144,288,144,0],[303,432,576,438,567,432,576,432,288,432,561,426,552,432,561,417,273]],303,288⟩,⟨39,48,(-16),(-16),[38,77],[],[[52,244,436,1012,1536,960,384,192,0],[1536,1344,768,192,0,192,716,1292,1484]],[[20,212,404,980,1556,960,384,192,0],[1556,1364,768,192,0,192,768,1344,1536]],[[0],[52,244,436,1012,1536,960,384,192,0],[1588,1780,1972,2548,3072,2880,2304,1728,1536,1728,2304,2828,3020,2444,1868,1676,1484]],[[0],[20,212,404,980,1556,960,384,192,0],[1576,1768,1960,2536,3112,2920,2324,1748,1556,1748,2324,2900,3092,2496,1920,1728,1536]],1536,1556⟩,⟨40,32,(-16),(-2),[39],[79],[[8192,6272,4608,3200,2048,1152,512,128,0]],[[128,0,128,512,1152,2048,3200,4608,6272]],[[0],[8192,6272,4608,3200,2048,1152,512,128,0]],[[0],[128,0,128,512,1152,2048,3200,4608,6272]],0,0⟩]
set_option maxRecDepth 200000 in
private def h1_7_c48_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[],[(28,0)],[(11,1),(29,0)],[(5,2),(30,0)],[(0,4),(2,3),(12,1),(31,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,3),(7,2)],[(15,1)],[],[(0,5),(4,2),(8,2),(16,1)],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,4),(10,1),(19,1)],[(3,4)],[(0,6),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,5),(13,2)],[(0,7),(8,3),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(28,1)],[(7,3),(17,2)],[(11,3),(29,1)],[(3,6)],[(5,5),(18,2),(30,1)],[],[],[(1,6),(19,2)]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_c48_ok_s1 : checkS1 h1_7_c48_pins 2 (-1) h1_7_c48_rows1 h1_7_c48_cols1 h1_7_c48_forbMs (List.replicate 81 0) h1_7_c48_bands1 h1_7_c48_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_c48_ok_tot1 : (decide (sumI h1_7_c48_rows1 + sumI h1_7_c48_cols1 + sumElem (fun b => b.mX + b.mY) h1_7_c48_bands1 < 2 * (4 * (298845 + 1)))) = true := by rfl
private theorem h1_7_c48_kill (q : Bij81) (ob : ObeysPins h1_7_c48_pins q.f) (hforb : ∀ i, i < 81 → (nthD h1_7_c48_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298845 + 1) :=
  kill_by_S1 h1_7_c48_ok_s1 (of_decide_eq_true h1_7_c48_ok_tot1) (by decide) q ob hforb

private def h1_7_p48_79_pins : List (Nat × Nat) := [(35,72),(47,79),(59,0),(71,8),(79,7)]
private def h1_7_p48_79_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h1_7_p48_79_rows1 : List Int := [31136,31776,32008,32648,32208,34088,32248,33028,31921,34362,28381,37521,28580,34404,35904,34975,27740,38453,28548,36689,35665,34610,27985,37674,33479,34952,35813,38500,26748,40106,27204,37148,35771,34364,36989,46976,28404,35163,36007,36064,31136,40780,31136,36805,39111,31753,31136,36900,32248,38136,32884,37391,31136,40791,34213,40297,33652,31028,31136,57472,31136,31396,38999,37287,34420,40951,31136,36754,33097,41343,31136,55168,31136,32540,39409,37687,34405,41381,31136,40100,35897]
private def h1_7_p48_79_cols1 : List Int := [0,-9986,-16406,-19714,-20731,-19714,-16416,0,0,-9975,-18553,-23508,-26048,-26804,-26048,-23508,-18563,-9985,-16351,-23508,-27496,-29308,-29840,-29308,-27496,-23508,-16361,-19714,-26048,-29308,-30488,-30812,-30488,-29308,-26048,-19714,-20661,-26804,-29840,-30812,-31136,-30812,-29840,-26804,-20701,-19679,-26048,-29308,-30488,-30812,-30488,-29308,-26048,-19674,-16311,-23508,-27496,-29308,-29840,-29308,-27496,-23508,-16321,-9925,-18532,-23508,-26048,-26804,-26048,-23508,-18542,-9935,0,-9844,-16303,-19686,-20679,-19686,-16313,0,0]
set_option maxRecDepth 200000 in
private def h1_7_p48_79_bands1 : List Band1 := [⟨8,4,(-64),(-36),[7,15,23,31,39,55,63],[71,79,47],[[52,501,385,501,497,501,385,501,0],[0,16,155,274,278,274,206,86,73],[392,782,786,314,0,318,786,772,282],[137,100,0,133,1,133,8,100,137],[0,449,709,725,630,1564,2427,3160,3220],[741,730,741,280,0,329,741,720,741],[21,18,0,18,2,18,2,18,21]],[[0,560,516,560,516,560,516,560,40],[783,739,783,739,668,492,421,210,0],[3157,3086,2875,1888,1461,992,1039,520,0],[44,0,44,44,28,44,44,44,44],[2677,2693,2199,1183,566,652,1244,0,996],[729,689,729,331,0,305,729,404,729],[16,0,16,16,0,16,12,16,16]],[[0],[52,501,385,501,497,501,385,501,0],[52,501,517,656,775,779,775,779,775,779,775,779,775,707,587,574,73],[444,893,1283,1299,1438,1557,1561,1565,1561,1565,1561,1565,1561,1565,1561,1565,1561,1565,1561,1547,1479,1360,1346,856,355],[581,1030,1420,1436,1575,1694,1698,1702,1698,1702,1698,1702,1698,1702,1698,1702,1698,1702,1698,1702,1698,1702,1698,1702,1698,1702,1698,1684,1616,1497,1483,993,492],[581,1030,1479,1869,2129,2145,3008,3741,4190,4580,4640,4735,4854,4914,4918,4922,4918,4922,4918,4922,4918,4922,4918,4922,4918,4922,4918,4922,4918,4922,4918,4922,4918,4922,4918,4904,4836,4717,4703,4213,3712],[1322,1771,2220,2610,2870,2886,3749,4482,4931,5321,5381,5476,5595,5655,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5663,5659,5645,5577,5458,5444,4954,4453],[1343,1792,2241,2631,2891,2907,3770,4503,4952,5342,5402,5497,5616,5676,5680,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5681,5684,5680,5666,5598,5479,5465,4975,4474]],[[0],[0,560,516,560,516,560,516,560,40],[783,1343,1299,1343,1299,1343,1299,1343,1299,1343,1299,1228,1052,981,770,560,40],[3940,4500,4456,4500,4456,4500,4456,4500,4456,4500,4456,4385,4314,4138,4067,3856,3646,3435,2915,2021,1809,1599,1080,560,40],[3984,4544,4500,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4544,4500,4429,4358,4182,4111,3900,3690,3479,2959,2065,1853,1643,1124,604,84],[6661,7221,7237,7221,7237,7237,7237,7237,7237,7237,7237,7237,7237,7237,7237,7237,7237,7237,7237,7193,7122,7051,6875,6804,6593,6383,6172,5678,5355,5178,5107,4896,4686,4475,3955,3061,2849,2639,2120,1600,1080],[7390,7950,7966,7950,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7966,7922,7851,7780,7604,7533,7322,7112,6901,6407,6084,5907,5836,5625,5415,5204,4684,3790,3578,3368,2849,2329,1809],[7406,7966,7982,7966,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7982,7938,7867,7796,7620,7549,7338,7128,6917,6423,6100,5923,5852,5641,5431,5220,4700,3806,3594,3384,2865,2345,1825]],5681,7982⟩,⟨9,6,(-56),(-56),[8,17,26,44,53,62,80],[71,35],[[52,833,801,836,836,836,801,833,0],[32,0,29,18,18,18,23,21,20],[149,117,0,145,143,142,32,124,137],[312,265,309,183,0,187,303,301,286],[1056,1054,866,296,0,328,869,1045,1043],[204,196,220,140,0,138,214,213,211],[125,18,0,121,119,118,32,25,113]],[[0,851,822,854,854,854,822,851,40],[43,43,0,10,40,40,43,43,43],[109,84,0,109,109,66,25,109,109],[286,138,286,148,0,147,286,138,286],[956,956,855,337,0,342,870,332,956],[211,13,211,149,0,130,202,25,211],[49,0,25,49,49,6,40,25,49]],[[0],[52,833,801,836,836,836,801,833,0],[84,865,833,868,868,868,865,865,854,862,859,859,857,856,854,853,20],[233,1014,982,1017,1017,1017,1014,1014,1013,1011,1010,1008,1007,1005,1004,1002,1001,999,998,996,995,993,991,990,157],[545,1326,1294,1329,1329,1329,1326,1326,1325,1323,1322,1320,1319,1317,1316,1314,1313,1311,1310,1308,1307,1305,1304,1302,1301,1299,1298,1296,1294,1293,1291,1276,443],[1601,2382,2380,2385,2385,2385,2383,2382,2381,2379,2378,2376,2375,2373,2372,2370,2369,2367,2366,2364,2363,2361,2360,2358,2357,2355,2354,2352,2350,2349,2347,2346,2344,2343,2341,2339,2338,2336,2334,2319,1486],[1805,2586,2584,2602,2600,2605,2605,2605,2603,2602,2601,2599,2598,2596,2595,2594,2592,2591,2589,2588,2586,2585,2583,2582,2580,2579,2577,2576,2574,2573,2571,2570,2568,2567,2565,2563,2562,2560,2559,2557,2556,2554,2552,2551,2549,2547,2545,2530,1697],[1930,2711,2709,2727,2725,2730,2730,2730,2728,2727,2726,2724,2723,2722,2720,2719,2717,2716,2715,2713,2712,2710,2709,2707,2706,2704,2703,2701,2700,2698,2697,2695,2694,2692,2691,2689,2688,2686,2685,2683,2681,2680,2678,2677,2675,2674,2672,2670,2669,2667,2665,2664,2662,2660,2658,2643,1810]],[[0],[0,851,822,854,854,854,822,851,40],[43,894,894,897,897,897,897,894,894,897,897,897,897,897,894,894,83],[152,1003,1003,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1003,1003,192],[438,1289,1289,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1292,1289,1289,478],[1394,2245,2245,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2248,2245,2245,1434],[1605,2456,2456,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2456,2456,1645],[1654,2505,2505,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2508,2505,2505,1694]],2700,2508⟩,⟨10,4,(-64),(-50),[9,19,29,39,49,69],[59,79],[[52,196,198,181,188,134,198,196,0],[0,144,780,924,1068,1458,1671,1659,1680],[496,886,701,166,0,619,1688,2345,2352],[0,927,1071,1215,1605,1804,2385,2775,2782],[159,162,70,171,0,162,38,166,154],[1926,1928,1298,497,0,497,1293,1931,1940]],[[0,233,235,171,206,208,235,233,39],[0,233,466,468,471,704,937,939,954],[596,829,646,136,0,645,1558,1009,2024],[209,236,43,13,0,12,28,40,11],[119,121,87,151,0,134,99,148,153],[1832,1844,1279,423,0,423,1306,499,1876]],[[0],[52,196,198,181,188,134,198,196,0],[52,196,832,976,1120,1510,1723,1867,1869,1876,1878,1861,1869,1867,1878,1876,1680],[548,938,1328,1718,1862,2006,2396,2609,2753,3177,3321,3465,3855,4068,4212,4219,4221,4228,4230,4214,4221,4223,4230,4228,4032],[548,1475,1865,2255,2645,2789,2933,3323,3713,4103,4493,4637,4781,5171,5384,5562,5952,6096,6240,6630,6843,6987,6994,7001,7003,7010,7012,6996,7003,7005,7012,7010,6814],[707,1634,2024,2414,2804,2948,3092,3482,3872,4262,4652,4796,4940,5330,5543,5721,6111,6255,6399,6789,7002,7146,7153,7160,7163,7169,7172,7174,7181,7183,7172,7174,7176,7183,7181,7174,7172,7178,7176,7164,6968],[2633,3560,3950,4340,4730,4874,5018,5408,5798,6188,6578,6722,6866,7256,7469,7647,8037,8181,8325,8715,8928,9072,9079,9086,9089,9095,9098,9100,9107,9109,9111,9100,9103,9109,9112,9114,9121,9123,9112,9114,9116,9123,9121,9114,9112,9118,9116,9104,8908]],[[0],[0,233,235,171,206,208,235,233,39],[0,233,466,699,701,704,937,1170,1172,1187,1189,1145,1172,1174,1189,1187,993],[596,829,1062,1295,1528,1530,1558,1791,2024,2257,2490,2723,2725,2728,2961,3194,3196,3211,3213,3169,3196,3198,3213,3211,3017],[805,1038,1271,1504,1737,1764,1767,2000,2233,2466,2699,2932,2959,2961,3170,3403,3430,3432,3447,3449,3405,3432,3434,3449,3447,3254,3224,3236,3241,3253,3251,3222,3028],[924,1157,1390,1623,1856,1883,1886,2119,2352,2585,2818,3051,3078,3080,3289,3522,3549,3551,3566,3581,3583,3598,3600,3581,3583,3595,3600,3602,3583,3585,3597,3602,3600,3407,3387,3389,3401,3406,3404,3375,3181],[2756,2989,3222,3455,3688,3715,3727,3951,4184,4417,4650,4883,4910,4922,5121,5354,5381,5393,5398,5413,5425,5430,5442,5444,5425,5427,5442,5457,5459,5474,5476,5457,5459,5471,5476,5478,5459,5461,5473,5478,5476,5283,5263,5265,5277,5282,5280,5251,5057]],9103,5427⟩,⟨11,10,(-56),(-56),[10,21,32,43,54,65,76],[],[[52,1897,1971,1971,1945,1971,1971,1897,0],[0,93,119,93,93,47,119,119,45],[24,79,53,53,0,38,74,79,16],[290,154,0,261,244,290,28,218,290],[52,209,209,169,209,169,209,209,0],[917,917,796,267,0,253,777,917,917],[52,185,185,121,145,145,185,185,0]],[[0,1915,1977,1977,1963,1977,1977,1915,39],[3,86,86,14,86,0,72,86,42],[130,164,0,113,106,150,150,164,120],[214,112,0,216,171,216,10,137,216],[0,266,266,226,226,226,266,266,39],[853,853,760,250,0,287,813,192,853],[0,203,203,163,163,139,203,203,39]],[[0],[52,1897,1971,1971,1945,1971,1971,1897,0],[52,1897,1990,2064,2090,2090,2064,2090,2090,2090,2090,2090,2090,2090,2016,1942,45],[76,1921,2014,2088,2143,2169,2169,2143,2169,2169,2169,2169,2169,2169,2169,2169,2169,2169,2169,2169,2169,2106,2032,1958,61],[366,2211,2304,2378,2433,2459,2459,2433,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2459,2396,2322,2248,351],[418,2263,2420,2513,2587,2642,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2668,2605,2531,2457,2248,351],[1335,3180,3337,3430,3504,3559,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3585,3522,3448,3374,3165,1268],[1387,3232,3389,3522,3615,3689,3744,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3770,3707,3633,3559,3374,3165,1268]],[[0],[0,1915,1977,1977,1963,1977,1977,1915,39],[3,1918,2001,2063,2063,2063,2063,2063,2063,2063,2063,2049,2063,2063,2019,1957,81],[133,2048,2131,2193,2227,2227,2227,2227,2227,2227,2227,2227,2227,2227,2227,2227,2227,2227,2213,2227,2227,2183,2139,2077,201],[347,2262,2345,2407,2441,2441,2441,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2429,2443,2443,2399,2355,2293,417],[347,2262,2528,2611,2673,2707,2707,2707,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2709,2665,2621,2559,2332,456],[1200,3115,3381,3464,3526,3560,3560,3560,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3562,3518,3474,3412,3185,1309],[1200,3115,3381,3584,3667,3729,3763,3763,3763,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3765,3721,3677,3615,3451,3224,1348]],3770,3765⟩,⟨12,4,(-16),(-18),[11,23],[59,71,35,47],[[70,86,40,214,140,174,0,54,38],[176,104,56,40,16,0,16,64,144]],[[256,240,16,176,101,176,26,48,0],[870,822,624,694,382,694,678,0,614]],[[0],[70,86,40,214,140,174,0,54,38],[246,262,216,390,318,350,278,230,214,230,278,358,284,318,144,198,182]],[[0],[256,240,16,176,101,176,26,48,0],[1126,1110,1062,1046,998,1046,998,918,870,854,870,854,742,790,678,662,614]],214,854⟩,⟨13,12,(-48),(-48),[12,25,38,51,64,77],[],[[52,1841,1897,1873,1873,1873,1897,1841,0],[67,84,84,35,84,0,84,84,84],[202,226,103,118,0,104,84,226,170],[236,0,63,236,193,236,63,19,236],[52,177,177,113,129,113,177,177,0],[1388,1388,1055,308,0,293,1148,1388,1346]],[[0,1859,1915,1891,1891,1891,1915,1859,40],[73,112,112,24,112,0,88,112,112],[428,468,193,315,0,359,385,468,428],[128,94,0,128,75,128,10,128,128],[0,195,195,131,147,131,195,195,40],[962,962,770,290,0,290,770,5,962]],[[0],[52,1841,1897,1873,1873,1873,1897,1841,0],[119,1908,1964,1981,1981,1957,1981,1981,1981,1981,1981,1957,1981,1981,1981,1925,84],[321,2110,2166,2190,2207,2207,2183,2207,2207,2207,2207,2207,2183,2207,2207,2207,2207,2207,2183,2207,2207,2207,2151,2095,254],[557,2346,2402,2426,2443,2443,2426,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2443,2387,2331,490],[609,2398,2523,2579,2603,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2620,2564,2508,2331,490],[1997,3786,3911,3967,3991,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,4008,3966,3910,3854,3677,1836]],[[0],[0,1859,1915,1891,1891,1891,1915,1859,40],[73,1932,1988,2027,2027,2003,2027,2027,2027,2027,2027,2003,2003,2027,2027,1971,152],[501,2360,2416,2456,2495,2495,2471,2495,2495,2495,2495,2495,2471,2495,2495,2495,2495,2495,2471,2471,2495,2495,2455,2399,580],[629,2488,2544,2584,2623,2623,2599,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2623,2583,2527,708],[629,2488,2683,2739,2779,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2778,2722,2567,748],[1591,3450,3645,3701,3741,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3780,3740,3684,3529,1710]],4008,3780⟩,⟨14,6,(-40),(-40),[13,27,41,55,69],[],[[52,185,177,153,145,121,177,185,0],[188,145,156,100,0,132,139,147,156],[1110,1117,896,312,0,291,871,1086,1078],[73,49,41,17,9,0,24,32,41],[209,200,96,24,0,24,96,168,192]],[[0,211,203,139,163,139,203,211,40],[56,22,56,18,0,8,56,48,56],[1073,1065,933,379,0,356,931,401,1073],[32,24,32,8,0,24,32,24,32],[224,216,96,24,0,24,80,152,224]],[[0],[52,185,177,153,145,121,177,185,0],[240,373,365,341,333,309,365,373,333,341,333,309,317,324,333,341,156],[1350,1483,1490,1482,1458,1450,1475,1483,1490,1451,1458,1450,1427,1451,1459,1451,1458,1419,1411,1403,1410,1419,1427,1419,1234],[1423,1556,1563,1555,1531,1523,1548,1556,1563,1539,1531,1523,1500,1524,1532,1524,1531,1507,1499,1491,1483,1492,1500,1492,1499,1460,1452,1444,1451,1460,1468,1460,1275],[1632,1765,1772,1764,1755,1732,1757,1765,1772,1763,1755,1747,1723,1733,1741,1748,1755,1731,1723,1715,1692,1716,1724,1716,1723,1699,1691,1683,1675,1684,1692,1684,1691,1652,1644,1636,1643,1652,1660,1652,1467]],[[0],[0,211,203,139,163,139,203,211,40],[56,267,259,267,259,221,259,267,259,267,259,211,259,267,259,267,96],[1129,1340,1332,1340,1332,1324,1332,1340,1332,1340,1332,1340,1332,1340,1332,1340,1332,1340,1332,1284,1332,1340,1332,1340,1169],[1161,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1364,1372,1201],[1385,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1588,1596,1425]],1692,1588⟩,⟨15,8,(-40),(-40),[14,29,44,74],[59],[[86,2,7,36,26,0,7,2,34],[58,86,3,7,36,27,0,114,87],[111,85,66,39,26,0,32,27,34],[323,229,284,188,0,104,244,239,246]],[[28,26,31,0,38,6,31,26,67],[0,202,201,209,214,212,323,321,615],[20,52,27,32,0,32,37,62,30],[256,224,229,123,0,123,259,234,266]],[[0],[86,2,7,36,26,0,7,2,34],[144,172,89,94,122,113,86,200,173,121,150,140,114,121,116,148,121],[255,283,257,238,233,224,198,311,285,266,261,251,225,232,227,259,233,214,187,174,148,180,175,182,155],[578,606,580,567,556,547,521,634,608,595,584,574,548,555,550,582,556,543,517,498,471,503,498,505,479,466,439,424,419,426,421,428,401]],[[0],[28,26,31,0,38,6,31,26,67],[28,230,229,237,242,240,351,349,643,641,646,615,653,621,646,641,682],[48,250,282,281,289,294,371,403,663,695,693,698,673,705,680,705,703,734,709,715,683,714,719,744,712],[304,506,538,537,545,550,627,659,919,951,949,954,929,961,936,961,959,990,965,971,939,971,975,1000,969,1000,975,981,978,1003,985,1010,978]],471,939⟩,⟨16,8,(-24),(-12),[15,31,63],[79,47],[[101,80,76,71,50,36,25,4,0],[112,91,76,66,45,40,19,15,0],[112,91,76,71,39,46,25,15,0]],[[0,96,192,288,411,535,554,727,823],[0,96,192,288,412,535,631,727,823],[0,96,192,288,411,535,631,727,823]],[[0],[101,80,76,71,50,36,25,4,0],[213,192,188,183,162,148,137,116,112,91,86,71,51,40,25,15,0],[325,304,300,295,274,260,254,234,229,208,198,183,163,158,142,132,117,101,86,71,61,46,30,15,0]],[[0],[0,96,192,288,411,535,554,727,823],[0,96,192,288,412,535,631,727,823,947,1070,1166,1262,1358,1454,1550,1646],[0,96,192,288,412,535,631,727,823,947,1070,1166,1262,1358,1482,1605,1701,1797,1893,1989,2085,2181,2277,2373,2469]],163,695⟩,⟨17,16,(-32),(-32),[16,33,50,67],[],[[52,2065,2249,2249,2201,2249,2249,2065,0],[52,109,109,73,109,109,109,109,0],[52,553,524,553,513,553,524,553,0],[181,122,117,181,152,181,0,101,152]],[[0,2083,2219,2219,2219,2219,2219,2083,40],[0,128,128,128,128,128,128,128,40],[0,571,456,571,531,571,456,571,40],[64,54,0,64,64,64,0,64,64]],[[0],[52,2065,2249,2249,2201,2249,2249,2065,0],[104,2117,2301,2358,2358,2358,2358,2358,2358,2358,2358,2358,2358,2358,2249,2065,0],[156,2169,2670,2854,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2911,2802,2618,2065,0],[337,2350,2851,3035,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3092,3063,3063,3063,2954,2770,2217,152]],[[0],[0,2083,2219,2219,2219,2219,2219,2083,40],[0,2083,2219,2347,2347,2347,2347,2347,2347,2347,2347,2347,2347,2347,2259,2123,80],[0,2083,2654,2790,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2918,2830,2694,2163,120],[64,2147,2718,2854,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2982,2894,2758,2227,184]],3092,2982⟩,⟨18,6,(-16),(-16),[17,53],[71,35],[[114,90,114,140,0,104,80,47,23],[117,84,60,36,24,0,24,50,26]],[[33,57,129,153,0,123,95,67,43],[110,82,54,30,24,0,24,48,120]],[[0],[114,90,114,140,0,104,80,47,23],[231,207,231,257,224,221,197,164,140,164,190,166,154,130,106,73,49]],[[0],[33,57,129,153,0,123,95,67,43],[143,167,239,263,235,233,205,177,153,177,249,273,171,243,215,187,163]],140,153⟩,⟨19,18,(-32),(-32),[18,37,56,75],[],[[51,1840,1906,1882,1906,1882,1906,1840,0],[24,0,24,0,24,0,24,21,24],[52,329,273,329,257,329,273,329,0],[75,72,18,72,54,72,0,72,96]],[[0,1859,1939,1915,1924,1915,1939,1859,39],[17,14,17,0,17,0,17,4,17],[0,347,291,347,275,347,291,347,40],[21,8,0,8,11,8,10,8,11]],[[0],[51,1840,1906,1882,1906,1882,1906,1840,0],[75,1864,1930,1906,1930,1906,1930,1906,1930,1927,1930,1927,1930,1927,1930,1864,24],[127,1916,2193,2259,2235,2259,2235,2259,2235,2259,2256,2259,2256,2259,2256,2259,2256,2259,2256,2259,2256,2259,2193,1864,24],[202,1991,2268,2334,2331,2334,2331,2334,2331,2334,2331,2355,2331,2355,2331,2355,2331,2355,2352,2355,2352,2355,2352,2355,2352,2355,2352,2355,2352,2355,2289,1960,120]],[[0],[0,1859,1939,1915,1924,1915,1939,1859,39],[17,1876,1956,1953,1956,1939,1956,1953,1956,1943,1956,1939,1956,1943,1956,1876,56],[17,1876,2223,2303,2300,2303,2300,2303,2300,2303,2300,2303,2300,2303,2300,2303,2290,2303,2290,2303,2290,2303,2223,1916,96],[38,1897,2244,2324,2321,2324,2321,2324,2321,2324,2321,2324,2321,2324,2321,2324,2311,2324,2311,2324,2311,2324,2311,2314,2311,2314,2311,2314,2311,2314,2234,1927,107]],2331,2311⟩,⟨20,8,(-32),(-18),[19,39],[59,79],[[2048,1568,1152,800,512,226,128,32,0],[2048,1568,1152,800,512,288,128,32,0]],[[981,729,589,501,336,265,128,32,0],[981,949,812,716,576,480,256,96,0]],[[0],[2048,1568,1152,800,512,226,128,32,0],[4096,3616,3200,2848,2560,2336,2176,2080,2048,1568,1152,800,512,288,128,32,0]],[[0],[981,729,589,501,336,265,128,32,0],[1962,1930,1793,1697,1557,1461,1237,1077,981,949,812,716,576,480,256,96,0]],0,949⟩,⟨21,12,(-24),(-24),[20,41,62],[],[[189,126,48,30,44,0,48,108,137],[203,155,92,44,0,29,77,137,93],[204,160,96,48,0,15,63,122,94]],[[150,120,60,0,45,0,72,120,160],[151,129,60,0,41,24,72,115,161],[105,138,70,22,0,41,89,137,115]],[[0],[189,126,48,30,44,0,48,108,137],[392,344,281,233,247,218,266,326,340,292,229,181,137,185,245,274,230],[596,552,504,441,451,422,470,530,544,500,452,389,341,389,449,478,434,390,326,278,308,367,396,368,324]],[[0],[150,120,60,0,45,0,72,120,160],[301,279,249,189,196,174,223,271,311,289,221,161,206,192,235,281,321],[406,439,417,387,327,342,390,438,416,449,427,359,312,360,408,448,426,459,391,343,329,372,418,458,436]],341,312⟩,⟨22,10,(-24),(-24),[21,43,65],[],[[180,148,68,28,0,28,68,123,83],[152,180,109,69,29,0,40,94,123],[271,243,160,40,0,40,160,214,177]],[[100,118,63,23,0,38,78,118,100],[118,95,40,0,18,0,40,80,112],[232,215,160,40,0,40,154,192,232]],[[0],[180,148,68,28,0,28,68,123,83],[332,360,328,257,217,180,220,275,303,271,192,152,123,163,217,246,206],[603,631,603,571,500,460,492,546,574,546,514,435,395,435,489,517,489,449,369,337,377,431,460,423,383]],[[0],[100,118,63,23,0,38,78,118,100],[218,236,213,158,118,156,196,236,218,230,175,136,118,158,198,230,212],[450,468,451,428,373,388,428,468,451,468,445,390,351,390,430,468,450,462,407,368,352,390,430,462,444]],395,351⟩,⟨23,22,(-24),(-24),[22,45,68],[],[[52,2009,2127,2140,2084,2140,2127,2009,0],[52,889,854,868,876,868,854,889,0],[52,497,462,476,428,476,462,497,0]],[[0,2027,2123,2136,2102,2136,2123,2027,40],[0,907,873,886,894,886,873,907,40],[0,515,369,494,446,494,427,515,40]],[[0],[52,2009,2127,2140,2084,2140,2127,2009,0],[104,2061,2898,3016,3029,2995,3029,3016,3008,3016,3029,2995,3029,3016,2898,2009,0],[156,2113,2950,3395,3513,3526,3492,3526,3513,3505,3513,3526,3492,3526,3513,3505,3513,3526,3492,3526,3513,3395,2898,2009,0]],[[0],[0,2027,2123,2136,2102,2136,2123,2027,40],[0,2027,2934,3030,3043,3009,3043,3030,3022,3030,3043,3009,3043,3030,2934,2067,80],[0,2027,2934,3449,3545,3558,3524,3558,3545,3537,3545,3558,3524,3558,3545,3537,3545,3558,3524,3558,3545,3449,2974,2107,120]],3492,3524⟩,⟨24,8,(-8),6,[23],[71,47],[[512,288,128,32,0,32,128,288,512]],[[0,224,512,864,1280,1760,2304,2912,3584]],[[0],[512,288,128,32,0,32,128,288,512]],[[0],[0,224,512,864,1280,1760,2304,2912,3584]],0,(-288)⟩,⟨25,20,(-24),(-24),[24,49,74],[],[[52,385,324,367,303,367,305,385,0],[106,44,87,26,64,0,80,18,82],[186,122,160,32,0,80,160,90,160]],[[0,405,325,384,320,384,322,402,39],[99,35,80,0,58,17,77,18,77],[163,121,180,80,0,80,160,99,163]],[[0],[52,385,324,367,303,367,305,385,0],[158,491,430,473,411,473,411,491,429,472,411,449,385,465,403,467,82],[344,677,616,659,597,659,597,677,615,658,597,635,571,651,589,653,589,632,571,625,563,627,563,627,242]],[[0],[0,405,325,384,320,384,322,402,39],[99,504,440,485,419,483,422,501,437,482,402,461,419,479,420,479,116],[262,667,625,684,620,665,604,664,622,681,617,662,582,661,600,664,600,659,579,639,582,642,583,642,279]],571,582⟩,⟨26,12,(-24),(-24),[25,51,77],[],[[256,210,66,18,0,18,66,210,188],[246,239,95,47,0,7,55,199,217],[286,268,124,48,0,48,13,240,246]],[[209,203,59,11,0,35,83,203,209],[209,198,54,6,0,6,54,174,205],[384,377,192,48,0,48,192,240,384]],[[0],[256,210,66,18,0,18,66,210,188],[502,495,449,305,257,264,312,456,473,427,283,235,217,265,409,427,405],[788,781,763,717,573,550,598,742,759,741,695,551,504,552,696,713,719,673,529,481,505,649,667,673,651]],[[0],[209,203,59,11,0,35,83,203,209],[418,412,401,257,209,244,292,412,418,408,264,216,209,257,377,408,414],[802,796,789,778,634,628,676,796,802,796,785,641,593,641,761,796,802,792,648,600,593,641,761,792,798]],504,593⟩,⟨27,18,(-24),(-24),[26,53,80],[],[[192,143,105,33,49,0,72,136,152],[142,158,86,48,0,16,79,151,103],[191,143,105,33,48,0,72,136,152]],[[140,144,72,0,21,42,46,118,140],[123,144,72,0,4,26,98,102,123],[140,144,62,0,21,43,47,119,140]],[[0],[192,143,105,33,49,0,72,136,152],[334,350,301,263,192,208,271,343,295,310,238,200,152,223,287,303,255],[525,541,493,455,406,399,462,534,486,502,453,415,344,415,479,495,447,462,390,352,359,423,439,455,407]],[[0],[140,144,72,0,21,42,46,118,140],[263,284,288,216,144,166,238,242,263,284,212,140,144,216,238,242,263],[403,424,428,432,360,306,378,382,403,424,428,356,285,357,378,382,403,424,352,281,335,357,378,382,403]],344,285⟩,⟨28,12,(-16),(-16),[27,55],[],[[71,71,119,167,119,100,96,48,0],[167,119,71,67,48,0,48,96,96]],[[0,48,72,120,8,131,83,32,11],[120,96,48,0,48,11,59,83,131]],[[0],[71,71,119,167,119,100,96,48,0],[238,238,286,334,286,267,263,215,167,215,263,263,215,196,192,144,96]],[[0],[0,48,72,120,8,131,83,32,11],[120,168,192,240,216,251,227,179,131,179,203,251,214,262,214,163,142]],167,131⟩,⟨29,28,(-16),(-16),[28,57],[],[[52,2473,2585,2697,2681,2697,2585,2473,0],[52,1169,1057,945,961,945,1057,1169,0]],[[0,2491,2603,2715,2699,2715,2603,2307,2603],[0,1187,1075,963,979,963,1075,1187,1299]],[[0],[52,2473,2585,2697,2681,2697,2585,2473,0],[104,2525,3642,3754,3866,3850,3866,3754,3642,3754,3866,3850,3866,3754,3642,2473,0]],[[0],[0,2491,2603,2715,2699,2715,2603,2307,2603],[0,2491,3678,3790,3902,3886,3902,3790,3678,3790,3902,4014,3998,4014,3902,3790,3902]],3642,3678⟩,⟨30,8,(-16),(-16),[29],[59],[[2048,1568,1152,800,512,288,128,32,0]],[[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],0,0⟩,⟨31,30,(-16),(-16),[30,61],[],[[52,2273,2393,2513,2481,2513,2393,2273,0],[52,1057,937,817,849,817,937,1057,0]],[[0,2291,2411,2531,2499,2531,2411,2195,2411],[0,1075,955,835,867,835,955,1075,1195]],[[0],[52,2273,2393,2513,2481,2513,2393,2273,0],[104,2325,3330,3450,3570,3538,3570,3450,3330,3450,3570,3538,3570,3450,3330,2273,0]],[[0],[0,2291,2411,2531,2499,2531,2411,2195,2411],[0,2291,3366,3486,3606,3574,3606,3486,3366,3486,3606,3726,3694,3726,3606,3486,3606]],3330,3366⟩,⟨32,16,(-16),(-16),[31,63],[],[[0,47,111,66,113,55,119,101,83],[36,18,0,64,6,53,8,72,119]],[[823,729,615,551,368,304,186,64,0],[823,701,583,519,336,272,158,64,0]],[[0],[0,47,111,66,113,55,119,101,83],[36,83,147,129,149,175,155,177,119,183,230,185,232,191,238,220,202]],[[0],[823,729,615,551,368,304,186,64,0],[1646,1552,1438,1374,1252,1134,1070,887,823,729,615,551,368,304,186,64,0]],119,823⟩,⟨33,20,(-16),(-16),[32,65],[],[[21,101,181,421,480,400,160,80,0],[480,400,160,80,0,59,139,379,459]],[[0,80,320,447,490,410,170,90,10],[480,400,160,80,0,43,123,250,490]],[[0],[21,101,181,421,480,400,160,80,0],[501,581,661,901,960,880,800,560,480,560,800,880,939,859,619,539,459]],[[0],[0,80,320,447,490,410,170,90,10],[480,560,800,927,970,890,810,570,490,570,810,937,980,900,660,580,500]],480,490⟩,⟨34,16,(-16),(-16),[33,67],[],[[0,64,128,100,77,64,128,64,0],[128,64,0,64,51,28,0,64,128]],[[0,64,128,64,75,64,128,64,0],[128,64,0,64,53,64,0,64,128]],[[0],[0,64,128,100,77,64,128,64,0],[128,192,256,228,205,192,256,192,128,192,256,228,205,192,256,192,128]],[[0],[0,64,128,64,75,64,128,64,0],[128,192,256,192,203,192,256,192,128,192,256,192,203,192,256,192,128]],128,128⟩,⟨35,24,(-16),(-16),[34,69],[],[[21,117,82,338,278,302,192,96,0],[338,242,132,36,60,0,96,221,317]],[[0,96,192,317,297,317,202,106,10],[307,211,96,0,20,0,96,221,317]],[[0],[21,117,82,338,278,302,192,96,0],[359,455,420,676,616,640,544,434,338,434,559,655,595,619,509,413,317]],[[0],[0,96,192,317,297,317,202,106,10],[307,403,499,624,604,624,528,413,317,413,538,634,614,634,519,423,327]],338,317⟩,⟨37,36,(-16),(-16),[36,73],[],[[52,1841,1985,2033,2049,1961,1985,1841,0],[52,721,577,601,513,529,577,721,0]],[[0,1859,2003,2051,2067,2051,2003,1859,1715],[843,699,555,507,491,507,555,699,0]],[[0],[52,1841,1985,2033,2049,1961,1985,1841,0],[104,1893,2562,2706,2754,2770,2682,2706,2562,2706,2754,2770,2682,2706,2562,1841,0]],[[0],[0,1859,2003,2051,2067,2051,2003,1859,1715],[843,2702,2846,2894,2910,2894,2846,2702,2558,2702,2750,2766,2750,2702,2558,2414,1715]],2562,2558⟩,⟨38,18,(-16),(-16),[37,75],[],[[49,93,165,107,144,72,144,72,0],[165,93,21,93,21,58,0,72,116]],[[0,72,144,72,134,72,144,82,10],[134,62,0,72,10,72,0,72,144]],[[0],[49,93,165,107,144,72,144,72,0],[214,258,330,272,309,258,309,237,165,237,281,223,260,216,260,188,116]],[[0],[0,72,144,72,134,72,144,82,10],[134,206,278,206,268,216,278,216,144,216,288,216,278,216,288,226,154]],165,144⟩,⟨39,24,(-16),(-16),[38,77],[],[[21,117,213,501,576,480,192,96,0],[576,480,192,96,0,75,171,459,555]],[[0,96,384,535,823,490,202,106,10],[813,717,384,96,0,96,384,535,823]],[[0],[21,117,213,501,576,480,192,96,0],[597,693,789,1077,1152,1056,960,672,576,672,960,1056,1131,1035,747,651,555]],[[0],[0,96,384,535,823,490,202,106,10],[813,909,1197,1348,1636,1540,1207,919,823,919,1207,1358,1646,1313,1025,929,833]],576,823⟩,⟨40,16,(-16),(-2),[39],[79],[[4096,3136,2304,1600,1024,576,256,64,0]],[[64,0,64,256,576,1024,1600,2304,3136]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[64,0,64,256,576,1024,1600,2304,3136]],0,0⟩]
set_option maxRecDepth 200000 in
private def h1_7_p48_79_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[],[(28,0)],[(11,1),(29,0)],[(5,2),(30,0)],[(0,4),(2,3),(12,1),(31,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,3),(7,2)],[(15,1)],[],[],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,4),(10,1),(19,1)],[(3,4)],[(0,5),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,5),(13,2)],[(0,6),(8,2),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(28,1)],[(7,3),(17,2)],[(11,3),(29,1)],[(3,6)],[(5,5),(18,2),(30,1)],[],[],[(1,6),(19,2)]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_p48_79_ok_s1 : checkS1 h1_7_p48_79_pins 1 (-1) h1_7_p48_79_rows1 h1_7_p48_79_cols1 h1_7_p48_79_forbMs (List.replicate 81 0) h1_7_p48_79_bands1 h1_7_p48_79_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_p48_79_ok_tot1 : (decide (sumI h1_7_p48_79_rows1 + sumI h1_7_p48_79_cols1 + sumElem (fun b => b.mX + b.mY) h1_7_p48_79_bands1 < 1 * (4 * (298845 + 1)))) = true := by rfl
private theorem h1_7_p48_79_kill (q : Bij81) (ob : ObeysPins h1_7_p48_79_pins q.f) (hforb : ∀ i, i < 81 → (nthD h1_7_p48_79_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298845 + 1) :=
  kill_by_S1 h1_7_p48_79_ok_s1 (of_decide_eq_true h1_7_p48_79_ok_tot1) (by decide) q ob hforb

private def h1_7_p48_80_pins : List (Nat × Nat) := [(35,72),(47,80),(59,0),(71,8),(79,7)]
private def h1_7_p48_80_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h1_7_p48_80_rows1 : List Int := [21248,21888,22120,22760,22320,24200,22360,23148,22028,24528,18444,27452,18684,24482,26016,24910,17796,28552,18636,26820,25664,24680,18068,27352,23580,25132,25910,28632,16852,30040,17308,26968,25960,24392,27080,46976,18508,25284,25884,26232,21248,30798,21248,26850,29180,21858,21248,47232,22360,28184,22988,27410,21248,30820,24316,30374,23756,21132,21248,57472,21248,21500,28936,27084,24568,31022,21248,26800,23201,31458,21248,55168,21248,22604,29512,27724,24524,31454,21248,40100,25958]
private def h1_7_p48_80_cols1 : List Int := [0,-28,-6420,-9796,-10788,-9796,-6420,0,0,-24,-8644,-13604,-16160,-16916,-16160,-13604,-8636,-16,-6412,-13604,-17608,-19420,-19952,-19420,-17608,-13604,-6404,-9796,-16160,-19420,-20600,-20924,-20600,-19420,-16160,-9796,-10776,-16916,-19952,-20924,-21248,-20924,-19952,-16916,-10776,-9796,-16160,-19420,-20600,-20924,-20600,-19420,-16160,-9792,-6408,-13604,-17608,-19420,-19952,-19420,-17608,-13604,-6400,-12,-8632,-13604,-16160,-16916,-16160,-13604,-8624,-4,0,0,-6400,-9796,-10780,-9796,-6400,0,0]
set_option maxRecDepth 200000 in
private def h1_7_p48_80_bands1 : List Band1 := [⟨8,4,(-64),(-34),[7,15,23,31,39,55,63],[71,79,47],[[8,508,492,508,492,508,492,508,0],[0,106,246,270,286,270,246,106,0],[456,744,760,316,0,316,760,736,432],[163,176,4,176,0,176,6,176,163],[0,500,788,568,1576,2076,2576,3328,3468],[738,722,738,350,0,350,738,722,738],[3,16,0,16,0,16,0,16,3]],[[0,544,424,544,496,544,424,544,0],[1004,884,864,884,864,648,432,216,0],[3908,3692,3208,2664,1428,1232,1688,1144,0],[64,24,64,68,64,68,0,68,46],[1928,1968,1468,660,0,108,612,888,672],[730,726,730,346,0,346,730,726,730],[18,14,18,22,18,22,6,22,0]],[[0],[8,508,492,508,492,508,492,508,0],[8,508,614,754,778,794,778,794,778,794,778,794,778,754,614,508,0],[464,964,1252,1358,1498,1522,1538,1554,1538,1554,1538,1554,1538,1554,1538,1554,1538,1554,1538,1514,1490,1350,1244,940,432],[627,1127,1415,1521,1661,1685,1701,1717,1730,1717,1730,1717,1730,1717,1730,1717,1730,1717,1730,1717,1730,1717,1730,1717,1730,1717,1701,1677,1653,1513,1407,1103,595],[627,1127,1627,1915,2203,2703,3203,3955,4455,4743,4883,4989,5129,5153,5169,5185,5198,5185,5198,5185,5198,5185,5198,5185,5198,5185,5198,5185,5198,5185,5198,5185,5198,5185,5169,5145,5121,4981,4875,4571,4063],[1365,1865,2365,2653,2941,3441,3941,4693,5193,5481,5621,5727,5867,5891,5907,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5936,5923,5907,5883,5859,5719,5613,5309,4801],[1368,1868,2368,2656,2944,3444,3944,4696,5196,5484,5624,5730,5870,5894,5910,5926,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5952,5939,5926,5910,5886,5862,5722,5616,5312,4804]],[[0],[0,544,424,544,496,544,424,544,0],[1004,1548,1428,1548,1500,1548,1428,1548,1428,1408,1428,1408,1192,976,760,544,0],[4912,5456,5336,5456,5408,5456,5336,5456,5336,5316,5336,5316,5100,4884,4668,4452,4236,3752,3208,2664,2448,2232,1688,1144,0],[4976,5520,5480,5520,5524,5520,5524,5520,5524,5520,5524,5520,5524,5502,5524,5502,5384,5404,5384,5362,5146,4930,4714,4498,4282,3798,3254,2710,2494,2278,1734,1190,46],[6904,7448,7488,7448,7488,7492,7488,7492,7488,7492,7488,7492,7488,7492,7470,7492,7470,7352,7372,7352,7330,7114,6898,6682,6466,6272,6250,6034,5818,5602,5386,5170,4954,4470,3926,3382,3166,2950,2406,1862,718],[7634,8178,8218,8214,8218,8222,8218,8222,8218,8222,8218,8222,8218,8222,8218,8222,8218,8222,8218,8222,8218,8222,8218,8222,8200,8098,8102,8082,8060,7844,7628,7412,7196,7002,6980,6764,6548,6332,6116,5900,5684,5200,4656,4112,3896,3680,3136,2592,1448],[7652,8196,8236,8232,8236,8240,8236,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8240,8244,8222,8200,8124,8104,8082,8060,7844,7628,7412,7196,7002,6980,6764,6548,6332,6116,5900,5684,5200,4656,4112,3896,3680,3136,2592,1448]],5939,8240⟩,⟨9,6,(-56),(-56),[8,17,26,44,53,62,80],[71,35],[[8,844,844,844,844,844,844,844,0],[28,28,28,0,28,0,28,28,28],[140,132,0,140,140,140,4,140,140],[304,224,304,204,0,212,304,228,304],[1016,1016,888,364,0,364,892,1016,1016],[188,172,188,136,0,136,188,164,188],[116,92,0,116,116,116,4,92,116]],[[0,848,784,848,848,848,784,848,0],[24,24,24,0,24,0,24,24,24],[142,142,0,142,142,142,0,142,142],[304,304,304,204,0,208,304,300,304],[1008,1008,890,360,0,360,890,1008,1008],[248,12,248,200,64,196,244,0,248],[118,94,0,118,118,118,0,94,118]],[[0],[8,844,844,844,844,844,844,844,0],[36,872,872,872,872,872,872,872,872,872,872,872,872,872,872,872,28],[176,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,1012,168],[480,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,1316,472],[1496,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,2332,1488],[1684,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,2520,1676],[1800,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,2636,1792]],[[0],[0,848,784,848,848,848,784,848,0],[24,872,872,872,872,872,872,872,872,872,872,872,872,872,872,872,24],[166,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,1014,166],[470,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,1318,470],[1478,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,2326,1478],[1726,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,2574,1726],[1844,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,2692,1844]],2636,2692⟩,⟨10,4,(-64),(-50),[9,19,29,39,49,69],[59,79],[[8,136,136,112,136,112,136,136,0],[0,128,656,984,1112,1440,1676,1652,1676],[528,856,624,136,0,628,820,1548,1548],[0,880,1008,1336,728,1364,2320,2648,2648],[190,190,50,190,0,190,46,178,190],[1844,1844,1264,492,0,492,1264,1844,1844]],[[0,224,224,176,140,224,224,224,0],[0,224,448,448,448,672,896,896,896],[620,844,620,124,0,624,1516,2248,2248],[912,912,688,464,464,464,464,464,0],[178,178,46,178,0,178,64,170,178],[1828,1828,1256,488,0,488,1256,1828,1828]],[[0],[8,136,136,112,136,112,136,136,0],[8,136,664,992,1120,1448,1684,1812,1812,1812,1812,1788,1812,1812,1812,1812,1676],[536,864,1192,1520,1848,1976,2304,2540,2668,2668,2668,2668,2996,3232,3360,3360,3360,3360,3360,3360,3360,3360,3360,3360,3224],[536,1416,1744,2072,2400,2728,2856,3184,3512,3840,4168,4496,4624,4952,5188,5316,5316,5316,5316,5644,5880,6008,6008,6008,6008,6008,6008,6008,6008,6008,6008,6008,5872],[726,1606,1934,2262,2590,2918,3046,3374,3702,4030,4358,4686,4814,5142,5378,5506,5506,5506,5506,5834,6070,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6198,6062],[2570,3450,3778,4106,4434,4762,4890,5218,5546,5874,6202,6530,6658,6986,7222,7350,7350,7350,7350,7678,7914,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,8042,7906]],[[0],[0,224,224,176,140,224,224,224,0],[0,224,448,672,672,672,896,1120,1120,1120,1120,1120,1120,1120,1120,1120,896],[620,844,1068,1292,1516,1516,1516,2248,2472,2696,2920,2920,2920,3144,3368,3368,3368,3368,3368,3368,3368,3368,3368,3368,3144],[1532,1756,1980,2204,2428,2428,2428,3160,3384,3608,3832,3832,3832,4056,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4280,4056,3832,3832,3832,3832,3832,3608,3144],[1710,1934,2158,2382,2606,2606,2606,3338,3562,3786,4010,4010,4010,4234,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4458,4234,4010,4010,4010,4010,4010,3786,3322],[3538,3762,3986,4210,4434,4434,4434,5166,5390,5614,5838,5838,5838,6062,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6286,6062,5838,5838,5838,5838,5838,5614,5150]],8042,6286⟩,⟨11,10,(-56),(-56),[10,21,32,43,54,65,76],[],[[8,1908,1996,1996,1996,1996,1996,1908,0],[40,128,128,72,128,72,128,128,0],[16,76,64,68,0,76,76,76,28],[296,182,0,296,234,296,4,174,296],[8,220,220,196,220,196,220,220,0],[886,886,764,264,0,272,772,886,886],[8,180,180,140,140,140,180,180,0]],[[0,1912,2000,2000,2000,2000,2000,1912,0],[0,132,132,76,132,80,132,132,0],[12,68,60,60,0,68,68,68,16],[284,178,0,284,234,284,0,170,284],[0,248,248,224,224,224,248,248,0],[808,808,760,260,0,268,768,808,808],[0,184,184,144,144,144,184,184,0]],[[0],[8,1908,1996,1996,1996,1996,1996,1908,0],[48,1948,2036,2124,2124,2124,2124,2124,2124,2124,2124,2124,2124,2124,2036,1908,0],[64,1964,2052,2140,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2152,2064,1936,28],[360,2260,2348,2436,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2496,2448,2360,2232,324],[368,2268,2480,2568,2656,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2716,2668,2580,2452,2232,324],[1254,3154,3366,3454,3542,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3602,3554,3466,3338,3118,1210],[1262,3162,3374,3546,3634,3722,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3782,3734,3646,3518,3338,3118,1210]],[[0],[0,1912,2000,2000,2000,2000,2000,1912,0],[0,1912,2044,2132,2132,2132,2132,2132,2132,2132,2132,2132,2132,2132,2044,1912,0],[12,1924,2056,2144,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2200,2148,2060,1928,16],[296,2208,2340,2428,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2484,2432,2344,2212,300],[296,2208,2456,2588,2676,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2732,2680,2592,2460,2212,300],[1104,3016,3264,3396,3484,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3540,3488,3400,3268,3020,1108],[1104,3016,3264,3448,3580,3668,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3724,3672,3584,3452,3268,3020,1108]],3782,3724⟩,⟨12,4,(-16),(-16),[11,23],[59,71,35,47],[[168,128,4,216,136,212,0,116,164],[52,68,20,4,16,0,16,64,48]],[[344,264,0,200,128,200,152,136,148],[564,576,528,104,528,512,0,52,368]],[[0],[168,128,4,216,136,212,0,116,164],[220,236,196,268,284,264,280,232,216,232,280,264,276,260,180,228,212]],[[0],[344,264,0,200,128,200,152,136,148],[908,920,872,792,872,856,776,728,712,728,712,664,676,660,520,504,516]],216,712⟩,⟨13,12,(-48),(-48),[12,25,38,51,64,77],[],[[8,1852,1908,1884,1884,1884,1908,1852,0],[46,66,66,0,66,0,66,66,42],[436,492,356,396,0,404,364,492,448],[208,208,4,208,114,208,0,208,208],[0,144,144,96,96,96,144,144,0],[1100,1100,860,304,0,300,860,1100,1100]],[[0,1856,1912,1888,1888,1888,1912,1860,0],[38,70,70,0,70,0,70,70,42],[360,416,288,316,0,324,296,416,364],[274,8,78,274,192,274,78,0,274],[0,176,176,128,108,128,176,176,0],[1068,1068,760,300,0,300,924,1068,1068]],[[0],[8,1852,1908,1884,1884,1884,1908,1852,0],[54,1898,1954,1974,1974,1950,1974,1974,1974,1974,1974,1950,1974,1974,1950,1894,42],[490,2334,2390,2446,2466,2466,2442,2466,2466,2466,2466,2466,2442,2466,2466,2466,2466,2466,2442,2466,2466,2442,2398,2342,490],[698,2542,2598,2654,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2674,2650,2606,2550,698],[698,2542,2686,2742,2798,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2818,2794,2750,2694,2550,698],[1798,3642,3786,3842,3898,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3918,3894,3850,3794,3650,1798]],[[0],[0,1856,1912,1888,1888,1888,1912,1860,0],[38,1894,1950,1982,1982,1958,1982,1982,1982,1982,1982,1958,1982,1982,1954,1902,42],[398,2254,2310,2366,2398,2398,2374,2398,2398,2398,2398,2398,2374,2398,2398,2398,2398,2398,2374,2398,2398,2370,2318,2266,406],[672,2528,2584,2640,2672,2672,2648,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2672,2648,2672,2672,2644,2592,2540,680],[672,2528,2704,2760,2816,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2848,2820,2768,2716,2540,680],[1740,3596,3772,3828,3884,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3916,3888,3836,3784,3608,1748]],3918,3916⟩,⟨14,6,(-40),(-40),[13,27,41,55,69],[],[[8,214,212,164,182,164,212,214,0],[36,34,32,4,2,0,28,30,32],[1038,1040,924,356,0,356,912,1032,1034],[32,30,28,4,2,0,24,16,28],[222,216,96,24,0,24,96,216,214]],[[0,194,192,144,186,144,192,194,0],[116,98,116,92,0,92,116,98,116],[1034,1032,924,384,0,376,916,1032,1034],[26,10,26,2,0,2,26,6,26],[218,216,96,24,0,24,96,216,218]],[[0],[8,214,212,164,182,164,212,214,0],[44,250,248,246,244,216,248,250,248,246,244,216,240,242,244,246,32],[1082,1288,1290,1288,1286,1284,1286,1288,1290,1288,1286,1284,1278,1280,1282,1284,1286,1280,1278,1272,1274,1276,1278,1280,1066],[1114,1320,1322,1320,1318,1316,1318,1320,1322,1320,1318,1316,1314,1312,1314,1316,1318,1316,1314,1312,1306,1308,1310,1312,1314,1308,1306,1300,1302,1304,1306,1308,1094],[1336,1542,1544,1542,1540,1538,1540,1542,1544,1542,1540,1538,1536,1534,1536,1538,1540,1538,1536,1534,1528,1530,1532,1534,1536,1530,1528,1526,1524,1526,1528,1530,1528,1522,1520,1518,1520,1522,1524,1522,1308]],[[0],[0,194,192,144,186,144,192,194,0],[116,310,308,310,308,284,308,310,308,310,308,284,308,310,308,310,116],[1150,1344,1342,1344,1342,1340,1342,1344,1342,1344,1342,1344,1342,1344,1342,1344,1342,1344,1342,1340,1342,1344,1342,1344,1150],[1176,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1368,1370,1176],[1394,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1586,1588,1394]],1528,1586⟩,⟨15,8,(-40),(-40),[14,29,44,74],[59],[[40,16,12,4,28,4,12,0,32],[0,192,168,164,156,180,992,1024,1000],[48,24,36,12,24,0,32,8,28],[264,240,252,136,0,132,248,224,244]],[[28,8,16,0,28,8,16,4,28],[0,300,280,288,272,300,408,432,412],[28,8,24,4,20,0,24,4,20],[248,228,244,132,0,132,244,224,240]],[[0],[40,16,12,4,28,4,12,0,32],[40,232,208,204,196,220,1032,1064,1040,1036,1028,1052,1028,1036,1024,1056,1032],[88,280,256,268,244,268,1080,1112,1088,1100,1076,1100,1076,1096,1072,1104,1080,1092,1068,1080,1056,1088,1064,1084,1060],[352,544,520,532,508,532,1344,1376,1352,1364,1340,1364,1340,1360,1336,1368,1344,1356,1332,1344,1320,1352,1328,1348,1324,1336,1312,1336,1312,1332,1308,1328,1304]],[[0],[28,8,16,0,28,8,16,4,28],[28,328,308,316,300,328,436,460,440,448,436,460,440,448,436,460,440],[56,356,336,352,332,356,464,488,468,484,464,488,468,484,464,488,468,484,464,480,460,484,464,480,460],[304,604,584,600,580,604,712,736,716,732,712,736,716,732,712,736,716,732,712,728,708,732,712,728,708,724,704,728,708,724,704,720,700]],1320,708⟩,⟨16,8,(-24),(-10),[15,31,63],[79,47],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[32,32,0,32,0,32,0,32,32]],[[0,96,256,390,438,710,688,764,1164],[0,160,294,454,550,710,870,1004,1164],[0,134,294,454,550,710,844,1004,1164]],[[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]],[[0],[0,96,256,390,438,710,688,764,1164],[0,160,294,454,550,710,870,1004,1164,1324,1458,1618,1714,1874,2034,2168,2328],[0,160,294,454,614,748,908,1004,1164,1324,1458,1618,1778,1912,2072,2168,2328,2488,2622,2782,2878,3038,3198,3332,3492]],32,876⟩,⟨17,16,(-32),(-32),[16,33,50,67],[],[[8,2076,2260,2260,2260,2260,2260,2076,0],[8,144,144,144,144,144,144,144,0],[8,564,564,564,524,564,564,564,0],[168,108,104,168,168,168,0,104,168]],[[0,2080,2264,2264,2264,2264,2264,2080,0],[0,160,160,160,160,160,144,160,0],[0,568,424,568,528,568,424,568,0],[64,64,0,64,64,64,0,40,64]],[[0],[8,2076,2260,2260,2260,2260,2260,2076,0],[16,2084,2268,2404,2404,2404,2404,2404,2404,2404,2404,2404,2404,2404,2260,2076,0],[24,2092,2648,2832,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2968,2824,2640,2076,0],[192,2260,2816,3000,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,3136,2992,2808,2244,168]],[[0],[0,2080,2264,2264,2264,2264,2264,2080,0],[0,2080,2264,2424,2424,2424,2424,2424,2424,2424,2424,2424,2424,2424,2264,2080,0],[0,2080,2648,2832,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2992,2832,2648,2080,0],[64,2144,2712,2896,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,3056,2896,2712,2144,64]],3136,3056⟩,⟨18,6,(-16),(-16),[17,53],[71,35],[[52,68,92,164,0,160,88,56,32],[132,100,28,4,24,0,24,96,112]],[[36,60,84,156,0,156,84,52,28],[128,96,24,0,24,0,24,96,120]],[[0],[52,68,92,164,0,160,88,56,32],[184,200,224,296,264,292,260,188,164,188,260,276,256,272,200,168,144]],[[0],[36,60,84,156,0,156,84,52,28],[164,188,212,284,252,284,252,180,156,180,252,276,252,276,204,172,148]],164,156⟩,⟨19,18,(-32),(-32),[18,37,56,75],[],[[8,1852,1932,1908,1932,1908,1932,1852,0],[12,8,12,8,0,8,12,8,12],[8,340,268,340,268,340,268,340,0],[76,72,0,72,48,72,0,60,76]],[[0,1856,1936,1912,1936,1912,1936,1856,0],[4,0,4,0,4,0,4,0,4],[0,344,272,344,272,344,272,344,0],[76,72,0,72,60,72,0,64,76]],[[0],[8,1852,1932,1908,1932,1908,1932,1852,0],[20,1864,1944,1940,1944,1940,1944,1940,1944,1940,1944,1940,1944,1940,1944,1864,12],[28,1872,2204,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2204,1864,12],[104,1948,2280,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2280,1940,88]],[[0],[0,1856,1936,1912,1936,1912,1936,1856,0],[4,1860,1940,1936,1940,1936,1940,1936,1940,1936,1940,1936,1940,1936,1940,1860,4],[4,1860,2204,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2280,2284,2204,1860,4],[80,1936,2280,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2356,2360,2280,1936,80]],2356,2356⟩,⟨20,8,(-32),(-18),[19,39],[59,79],[[2048,1568,1152,800,444,288,128,32,0],[2048,1568,1152,800,512,288,128,32,0]],[[904,744,576,504,332,288,128,32,0],[904,872,712,616,496,400,256,96,0]],[[0],[2048,1568,1152,800,444,288,128,32,0],[4096,3616,3200,2848,2560,2336,2176,2080,2048,1568,1152,800,512,288,128,32,0]],[[0],[904,744,576,504,332,288,128,32,0],[1808,1776,1616,1520,1400,1304,1160,1000,904,872,712,616,496,400,256,96,0]],0,872⟩,⟨21,12,(-24),(-24),[20,41,62],[],[[256,208,64,0,32,0,60,204,248],[244,196,40,4,8,0,48,192,224],[236,240,96,48,0,44,92,236,216]],[[248,208,60,0,36,0,60,204,248],[256,216,60,0,36,8,68,212,248],[224,236,92,44,0,48,96,240,216]],[[0],[256,208,64,0,32,0,60,204,248],[500,452,404,260,276,256,304,448,492,444,288,252,256,252,396,440,472],[736,740,692,644,512,544,592,736,728,732,684,540,492,540,684,728,708,712,568,520,488,632,676,708,688]],[[0],[248,208,60,0,36,0,60,204,248],[504,464,424,276,292,256,316,460,504,464,308,248,284,272,416,460,496],[728,740,700,660,516,552,600,744,728,740,700,556,508,556,700,744,720,732,588,540,512,656,700,736,712]],492,508⟩,⟨22,10,(-24),(-24),[21,43,65],[],[[78,112,42,2,0,2,42,112,110],[112,114,44,4,2,0,40,110,112],[232,230,160,40,0,40,160,230,228]],[[112,114,44,4,2,0,44,114,112],[114,112,42,2,0,2,42,112,110],[298,300,160,40,0,40,160,296,298]],[[0],[78,112,42,2,0,2,42,112,110],[190,224,226,156,116,114,154,224,226,224,154,114,112,152,222,224,222],[422,456,458,456,386,346,386,456,458,456,454,384,344,384,454,456,454,452,382,342,382,452,454,452,450]],[[0],[112,114,44,4,2,0,44,114,112],[226,228,226,156,116,114,158,228,226,224,154,114,116,156,226,224,222],[524,526,528,526,456,416,456,526,528,526,524,454,414,454,524,526,524,522,452,412,452,522,524,522,520]],344,414⟩,⟨23,22,(-24),(-24),[22,45,68],[],[[8,2020,2137,2151,2116,2151,2137,2020,0],[8,900,865,879,887,879,865,900,0],[8,508,420,487,439,487,420,508,0]],[[0,2024,2141,2155,2120,2155,2141,2024,0],[0,904,869,883,891,883,869,904,0],[0,512,424,491,443,491,424,512,0]],[[0],[8,2020,2137,2151,2116,2151,2137,2020,0],[16,2028,2920,3037,3051,3016,3051,3038,3030,3038,3051,3016,3051,3037,2920,2020,0],[24,2036,2928,3428,3545,3559,3524,3559,3546,3538,3546,3559,3525,3559,3546,3538,3546,3559,3524,3559,3545,3428,2920,2020,0]],[[0],[0,2024,2141,2155,2120,2155,2141,2024,0],[0,2024,2928,3045,3059,3024,3059,3046,3038,3046,3059,3024,3059,3045,2928,2024,0],[0,2024,2928,3440,3557,3571,3536,3571,3558,3550,3558,3571,3537,3571,3558,3550,3558,3571,3536,3571,3557,3440,2928,2024,0]],3525,3537⟩,⟨24,8,(-8),8,[23],[71,47],[[512,288,128,32,0,32,128,288,512]],[[0,288,640,1056,1536,2080,2688,3360,4096]],[[0],[512,288,128,32,0,32,128,288,512]],[[0],[0,288,640,1056,1536,2080,2688,3360,4096]],0,(-512)⟩,⟨25,20,(-24),(-24),[24,49,74],[],[[8,398,318,380,316,380,318,398,0],[80,18,80,0,62,0,80,18,80],[160,98,160,80,0,80,160,98,160]],[[0,400,320,382,320,382,286,400,0],[80,18,80,0,62,0,62,18,80],[160,98,160,80,0,80,160,98,160]],[[0],[8,398,318,380,316,380,318,398,0],[88,478,416,478,398,460,398,478,416,478,398,460,398,478,416,478,80],[248,638,576,638,576,638,558,638,576,638,576,638,558,638,576,638,576,638,558,638,576,638,576,638,240]],[[0],[0,400,320,382,320,382,286,400,0],[80,480,418,480,400,462,400,480,418,480,400,462,400,462,418,480,80],[240,640,578,640,578,640,560,640,578,640,578,640,560,640,578,640,578,640,560,622,578,640,578,640,240]],558,560⟩,⟨26,12,(-24),(-24),[25,51,77],[],[[196,194,50,2,0,2,50,194,192],[194,192,48,4,2,0,48,192,194],[242,240,96,48,0,48,96,240,238]],[[196,194,50,2,0,2,50,194,192],[196,194,50,2,0,2,50,194,192],[334,336,192,48,0,48,28,332,334]],[[0],[196,194,50,2,0,2,50,194,192],[390,388,386,242,198,196,244,388,390,388,244,196,194,242,386,388,386],[632,630,628,626,482,438,486,630,632,630,628,484,436,484,628,630,628,626,482,434,482,626,628,626,624]],[[0],[196,194,50,2,0,2,50,194,192],[392,390,388,244,196,198,246,390,388,386,242,194,196,244,388,386,384],[726,728,726,724,580,532,580,724,726,724,722,578,530,578,722,724,722,720,576,528,576,720,722,720,718]],436,530⟩,⟨27,18,(-24),(-24),[26,53,80],[],[[136,128,72,0,8,0,68,120,128],[128,136,64,8,0,8,60,128,120],[136,120,72,0,8,0,68,120,128]],[[128,116,70,0,12,0,70,116,128],[116,128,58,12,0,12,58,128,116],[128,116,70,0,12,0,70,116,128]],[[0],[136,128,72,0,8,0,68,120,128],[264,272,264,208,136,144,196,264,256,264,192,136,128,196,248,256,248],[400,408,400,384,336,280,332,400,392,400,392,336,264,332,384,392,384,392,320,264,316,368,376,384,376]],[[0],[128,116,70,0,12,0,70,116,128],[244,256,244,198,128,140,186,256,244,256,186,140,128,198,244,256,244],[372,384,372,360,314,268,314,384,372,384,372,326,256,326,372,384,372,384,314,268,314,360,372,384,372]],264,256⟩,⟨28,12,(-16),(-16),[27,55],[],[[16,56,104,152,10,152,104,48,0],[152,96,48,0,48,0,48,96,136]],[[8,56,100,148,100,148,100,48,0],[148,96,48,0,48,0,48,92,140]],[[0],[16,56,104,152,10,152,104,48,0],[168,208,256,304,248,304,256,200,152,200,248,288,248,288,240,184,136]],[[0],[8,56,100,148,100,148,100,48,0],[156,204,248,296,248,296,248,196,148,196,240,288,240,288,240,188,140]],152,148⟩,⟨29,28,(-16),(-16),[28,57],[],[[8,2484,2596,2708,2692,2708,2596,2484,0],[8,1180,1068,956,972,956,1068,1180,0]],[[2600,2304,2600,2712,2696,2712,2600,2488,0],[0,1184,1072,960,976,960,1072,1184,1072]],[[0],[8,2484,2596,2708,2692,2708,2596,2484,0],[16,2492,3664,3776,3888,3872,3888,3776,3664,3776,3888,3872,3888,3776,3664,2484,0]],[[0],[2600,2304,2600,2712,2696,2712,2600,2488,0],[2600,3784,3672,3784,3896,3880,3896,3784,3672,3784,3896,3880,3896,3784,3672,3560,1072]],3664,3672⟩,⟨30,8,(-16),(-16),[29],[59],[[2048,1568,1152,800,512,288,128,32,0]],[[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],[[0],[2048,1568,1152,800,512,288,128,32,0]],0,0⟩,⟨31,30,(-16),(-16),[30,61],[],[[8,2284,2404,2524,2492,2524,2404,2284,0],[8,1068,948,828,860,828,948,1068,0]],[[2408,2288,2408,2528,2496,2528,2408,2288,0],[0,1072,952,832,864,832,952,1072,952]],[[0],[8,2284,2404,2524,2492,2524,2404,2284,0],[16,2292,3352,3472,3592,3560,3592,3472,3352,3472,3592,3560,3592,3472,3352,2284,0]],[[0],[2408,2288,2408,2528,2496,2528,2408,2288,0],[2408,3480,3360,3480,3600,3568,3600,3480,3360,3480,3600,3568,3600,3480,3360,3240,952]],3352,3360⟩,⟨32,16,(-16),(-16),[31,63],[],[[3,12,70,6,70,6,64,0,3],[67,70,6,64,0,64,0,58,67]],[[1146,960,768,704,512,448,256,64,0],[1146,954,762,698,506,442,224,64,0]],[[0],[3,12,70,6,70,6,64,0,3],[70,79,137,140,137,140,131,134,70,134,137,128,137,122,131,67,70]],[[0],[1146,960,768,704,512,448,256,64,0],[2292,2106,1914,1850,1658,1594,1402,1210,1146,960,890,704,512,448,256,64,0]],70,1146⟩,⟨33,20,(-16),(-16),[32,65],[],[[12,92,172,412,480,400,160,80,0],[480,400,160,80,0,68,148,388,468]],[[8,88,168,408,480,400,160,80,0],[480,400,160,80,0,72,152,392,472]],[[0],[12,92,172,412,480,400,160,80,0],[492,572,652,892,960,880,800,560,480,560,800,880,948,868,628,548,468]],[[0],[8,88,168,408,480,400,160,80,0],[488,568,648,888,960,880,800,560,480,560,800,880,952,872,632,552,472]],480,480⟩,⟨34,16,(-16),(-16),[33,67],[],[[0,64,128,80,128,80,128,64,0],[128,64,0,48,0,48,0,64,128]],[[0,64,128,80,116,80,144,64,0],[192,112,48,112,76,112,0,128,192]],[[0],[0,64,128,80,128,80,128,64,0],[128,192,256,208,256,208,256,192,128,192,256,208,256,208,256,192,128]],[[0],[0,64,128,80,116,80,144,64,0],[192,256,320,272,308,272,336,256,192,256,320,272,308,272,336,256,192]],128,192⟩,⟨35,24,(-16),(-16),[34,69],[],[[12,108,44,328,272,324,40,96,0],[328,232,100,4,56,0,96,220,316]],[[8,104,200,328,276,328,192,96,0],[328,232,96,0,52,0,96,224,320]],[[0],[12,108,44,328,272,324,40,96,0],[340,436,372,656,600,652,556,424,328,424,548,644,588,640,356,412,316]],[[0],[8,104,200,328,276,328,192,96,0],[336,432,528,656,604,656,560,424,328,424,552,648,596,648,512,416,320]],328,328⟩,⟨37,36,(-16),(-16),[36,73],[],[[8,1852,1996,2044,2060,2044,1996,1852,0],[8,732,588,540,524,540,588,732,0]],[[2000,1856,2000,2048,2064,2048,2000,1856,0],[0,736,592,544,528,544,592,736,592]],[[0],[8,1852,1996,2044,2060,2044,1996,1852,0],[16,1860,2584,2728,2776,2792,2776,2728,2584,2728,2776,2792,2776,2728,2584,1852,0]],[[0],[2000,1856,2000,2048,2064,2048,2000,1856,0],[2000,2736,2592,2736,2784,2800,2784,2736,2592,2736,2784,2800,2784,2736,2592,2448,592]],2584,2592⟩,⟨38,18,(-16),(-16),[37,75],[],[[0,72,144,72,144,72,144,72,0],[144,72,0,72,0,72,0,72,144]],[[0,72,144,72,144,72,144,72,0],[144,72,0,72,0,72,0,72,144]],[[0],[0,72,144,72,144,72,144,72,0],[144,216,288,216,288,216,288,216,144,216,288,216,288,216,288,216,144]],[[0],[0,72,144,72,144,72,144,72,0],[144,216,288,216,288,216,288,216,144,216,288,216,288,216,288,216,144]],144,144⟩,⟨39,24,(-16),(-16),[38,77],[],[[12,108,204,492,848,480,192,96,0],[848,752,384,96,0,96,384,740,836]],[[8,104,200,488,776,480,192,96,0],[776,680,384,96,0,96,384,672,768]],[[0],[12,108,204,492,848,480,192,96,0],[860,956,1052,1340,1696,1600,1232,944,848,944,1232,1588,1684,1316,1028,932,836]],[[0],[8,104,200,488,776,480,192,96,0],[784,880,976,1264,1552,1456,1160,872,776,872,1160,1448,1544,1248,960,864,768]],848,776⟩,⟨40,16,(-16),(-2),[39],[79],[[4096,3136,2304,1600,1024,576,256,64,0]],[[64,0,64,256,576,1024,1600,2304,3136]],[[0],[4096,3136,2304,1600,1024,576,256,64,0]],[[0],[64,0,64,256,576,1024,1600,2304,3136]],0,0⟩]
set_option maxRecDepth 200000 in
private def h1_7_p48_80_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[],[(28,0)],[(11,1),(29,0)],[(5,2),(30,0)],[(0,4),(2,3),(12,1),(31,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,3),(7,2)],[(15,1)],[],[],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,4),(10,1),(19,1)],[(3,4)],[(0,5),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,5),(13,2)],[(0,6),(8,2),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(28,1)],[(7,3),(17,2)],[(11,3),(29,1)],[(3,6)],[(5,5),(18,2),(30,1)],[],[],[(1,6),(19,2)]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_p48_80_ok_s1 : checkS1 h1_7_p48_80_pins 1 (-1) h1_7_p48_80_rows1 h1_7_p48_80_cols1 h1_7_p48_80_forbMs (List.replicate 81 0) h1_7_p48_80_bands1 h1_7_p48_80_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_7_p48_80_ok_tot1 : (decide (sumI h1_7_p48_80_rows1 + sumI h1_7_p48_80_cols1 + sumElem (fun b => b.mX + b.mY) h1_7_p48_80_bands1 < 1 * (4 * (298845 + 1)))) = true := by rfl
private theorem h1_7_p48_80_kill (q : Bij81) (ob : ObeysPins h1_7_p48_80_pins q.f) (hforb : ∀ i, i < 81 → (nthD h1_7_p48_80_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298845 + 1) :=
  kill_by_S1 h1_7_p48_80_ok_s1 (of_decide_eq_true h1_7_p48_80_ok_tot1) (by decide) q ob hforb

private def h1_17_pins : List (Nat × Nat) := [(59,0),(71,8),(79,17)]
private def h1_17_forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h1_17_rows1 : List Int := [128221879,130843319,131793591,134415031,132612791,140313271,132776631,135868229,131364808,141276449,116673737,154173794,117656779,141495877,147689189,147202290,114027085,157824110,117675235,151236157,146618197,142488271,115133643,165385725,137750795,143210242,147849080,158376274,110152905,164516350,112125369,155248453,146914874,141294060,152112870,160040793,117040569,144523571,147309210,152493776,128221879,167516966,128221879,151529652,160553078,130654751,128221879,165798309,132776631,156745380,135285962,153695594,128221879,167778641,140624027,165549961,138431690,127805671,128221879,235405312,128221879,132733323,160315050,155742033,141639835,168432897,128221879,151432475,136152219,170314607,128221879,225968128,128221879,133834983,161978018,154963951,141574299,170257854,128221879,164249600,148000762]
private def h1_17_cols1 : List Int := [0,-41128091,-67709599,-81259167,-85416331,-81244055,-67663564,-41088225,0,-41036986,-76622390,-96915173,-107381431,-110478007,-107381431,-96915173,-76622390,0,-67627312,-96915173,-113312439,-120734391,-122913463,-120734391,-113312439,-96915173,-67547571,-81236498,-107381431,-120734391,-125567671,-126894775,-125567671,-120734391,-107381431,-81219301,-85316114,-110478007,-122913463,-126894775,-128221879,-126894775,-122913463,-110478007,-85298917,-81169054,-107381431,-120734391,-125567671,-126894775,-125567671,-120734391,-107381431,-81129188,-67498076,-96915173,-113312439,-120734391,-122913463,-120734391,-113312439,-96915173,-67418335,-40907927,-76517093,-96915173,-107373874,-110478007,-107373874,-96915173,-76517093,-40892814,861243,-40932681,-67464371,-81235406,-85311643,-81220293,-67418335,-40892814,0]
set_option maxRecDepth 200000 in
private def h1_17_bands1 : List Band1 := [⟨8,16384,(-78),(-48),[7,15,23,31,39,47,55,63],[71,79],[[104688,2121633,1534927,2121633,2121633,2121633,1534927,2114076,0],[122977,0,122977,122977,122977,55533,55533,0,0],[2899975,2776998,3195597,1300512,0,1300512,3195597,3163004,3195597],[368639,368639,164941,368639,0,368639,164941,368639,368639],[0,2016945,4033889,4033889,4329511,6346456,8151655,10168599,10168599],[8239072,8534695,5879580,1679359,0,4274855,5840458,8593099,8593099],[3225259,2761580,3225259,1281394,0,1244999,3225259,2769225,3225259],[65536,65536,65536,65536,0,65536,65536,65536,65536]],[[17197,2323409,2290816,2323409,2134358,2323409,2290816,2323409,0],[953572,920979,883772,851179,883772,583141,544352,328634,0],[3064008,2022705,2585755,906678,0,1153709,3064008,3031415,3064008],[370430,344831,370430,370430,0,370430,344117,344831,370430],[8923839,8923839,7206010,4882600,0,1311867,4037619,3998829,1675419],[8978311,8436013,5641010,4718471,0,1757738,6211065,8796438,8978311],[3015219,2692463,3015219,1303374,0,1334297,3015219,2603808,3015219],[65536,65536,65536,65536,0,65536,39222,65536,65536]],[[0],[104688,2121633,1534927,2121633,2121633,2121633,1534927,2114076,0],[227665,2244610,2121633,2244610,2244610,2244610,2244610,2244610,2244610,2244610,2237053,2237053,2169609,2169609,2114076,2114076,0],[3127640,5144585,5021608,5440207,5317230,5440207,5440207,5440207,5440207,5440207,5440207,5440207,5440207,5440207,5440207,5440207,5440207,5440207,5432650,5432650,5365206,5365206,5309673,5309673,3195597],[3496279,5513224,5513224,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5808846,5801289,5801289,5733845,5733845,5678312,5678312,3564236],[3496279,5513224,7530169,9547113,9547113,9842735,11859680,13664879,15681823,15681823,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15977445,15969888,15969888,15902444,15902444,15846911,15846911,13732835],[11735351,13752296,15769241,17786185,18081808,18081808,20098752,21903951,23920895,24216518,24216518,24512140,24512140,24512140,24512140,24512140,24512140,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24570544,24562987,24562987,24495543,24495543,24440010,24440010,22325934],[14960610,16977555,18994500,21011444,21307067,21307067,23324011,25129210,27146154,27441777,27441777,27737399,27737399,27737399,27737399,27737399,27737399,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27795803,27788246,27788246,27720802,27720802,27665269,27665269,25551193],[15026146,17043091,19060036,21076980,21372603,21372603,23389547,25194746,27211690,27507313,27507313,27802935,27802935,27802935,27802935,27802935,27802935,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27861339,27853782,27853782,27786338,27786338,27730805,27730805,25616729]],[[0],[17197,2323409,2290816,2323409,2134358,2323409,2290816,2323409,0],[970769,3276981,3244388,3276981,3244388,3276981,3244388,3276981,3244388,3207181,3174588,3207181,2906550,2867761,2652043,2323409,0],[4034777,6340989,6308396,6340989,6308396,6340989,6308396,6340989,6308396,6340989,6308396,6340989,6308396,6340989,6308396,6340989,6308396,6271189,6238596,6271189,5970558,5931769,5716051,5387417,3064008],[4405207,6711419,6685820,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6711419,6685820,6711419,6678826,6641619,6616020,6641619,6340988,6302199,6086481,5757847,3434438],[13329046,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15635258,15602665,15565458,15565458,15565458,15264827,15226038,15010320,14681686,12963857,10640448,10339818,10301028,10085310,9756676,7433267,5109857],[22307357,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24613569,24580976,24543769,24543769,24543769,24243138,24204349,23988631,23659997,21942168,19618759,19318129,19279339,19063621,18734987,16411578,14088168],[25322576,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27628788,27596195,27558988,27558988,27558988,27258357,27219568,27003850,26675216,24957387,22633978,22333348,22294558,22078840,21750206,19426797,17103387],[25388112,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27694324,27661731,27624524,27624524,27624524,27323893,27285104,27069386,26740752,25022923,22699514,22398884,22360094,22144376,21815742,19492333,17168923]],27861339,27694324⟩,⟨9,24576,(-72),(-56),[8,17,26,35,44,53,62,80],[71],[[104688,3497889,3402489,3496523,3496523,3496523,3420816,3490332,0],[494857,399457,468972,328991,0,303103,417204,371627,391320],[338459,243059,24909,266998,286691,241113,0,151681,234923],[2460688,4948404,4853004,173342,0,5810391,9203592,12596792,12819814],[1408150,1248525,1382266,783532,0,761855,1321466,1284920,1304613],[4252017,4206439,3858084,1290165,0,1305836,3768164,4128787,4148481],[952297,767167,926413,491520,0,478874,874645,776341,848761],[201840,103536,32075,130379,150072,104494,6190,0,98304]],[[0,3485860,3317750,3484494,3492051,3484494,3317750,3485860,117057],[419642,345659,415515,374838,0,381482,407261,405197,403134],[359258,285275,0,353068,351004,348941,344,274979,342750],[11008794,10832284,7463481,4124207,0,788903,4118017,4115953,2331747],[1321122,1037805,1316995,817566,0,840235,1308741,1088312,1304614],[4198942,4196879,3882796,1297238,0,1314868,3858862,4184498,4182435],[865269,173569,861142,525553,0,548222,852888,211350,848761],[344196,245892,0,338005,335942,333878,344,233511,327688]],[[0],[104688,3497889,3402489,3496523,3496523,3496523,3420816,3490332,0],[599545,3992746,3897346,3991380,3991380,3991380,3965495,3985189,3889789,3959304,3913727,3913727,3887843,3907536,3861959,3881652,391320],[938004,4331205,4235805,4329839,4329839,4329839,4303954,4323648,4278071,4297763,4252187,4271880,4226303,4245995,4200418,4220112,4174534,4194227,4148650,4168343,4122766,4142459,4096882,4116575,626243],[3398692,6791893,9279609,9184209,9278243,9278243,10141596,13534797,16927997,17151019,17055619,17149653,17149653,17149653,17123768,17143462,17097885,17117577,17072001,17091694,17046117,17065809,17020232,17039926,16994348,17014041,16968464,16988157,16942580,16962273,16916696,16936389,13446057],[4806842,8200043,10687759,10592359,10686393,10686393,11549746,14942947,18336147,18559169,18463769,18557803,18557803,18557803,18531919,18551612,18506035,18525728,18480151,18499844,18454267,18473960,18428383,18448076,18402498,18422192,18376614,18396307,18350730,18370423,18324846,18344539,18298962,18318655,18273077,18292770,18247193,18266886,18221309,18241002,14750670],[9058859,12452060,14939776,14894198,14938410,14938410,15801763,19194964,22588164,22811186,22765608,22809820,22809820,22809820,22783936,22803629,22758052,22777745,22732168,22751861,22706284,22725977,22680400,22700093,22654516,22674209,22628632,22648325,22602748,22622441,22576864,22596557,22550979,22570673,22525095,22544788,22499211,22518904,22473327,22493020,22447443,22467136,22421558,22441251,22395674,22415367,22369790,22389483,18899151],[10011156,13404357,15892073,15846495,15890707,15890707,16754060,20147261,23540461,23763483,23717905,23762117,23762117,23762117,23736233,23755926,23710349,23730042,23684465,23704158,23658581,23678274,23632697,23652390,23606813,23626506,23580929,23600622,23555045,23574738,23529161,23548854,23503277,23522970,23477393,23497086,23451509,23471202,23425625,23445318,23399740,23419434,23373856,23393549,23347972,23367665,23322088,23341781,23296204,23315897,23270319,23290012,23244435,23264128,23218551,23238244,19747912],[10212996,13606197,16093913,16048335,16092547,16092547,16955900,20349101,23742301,23965323,23919745,23963957,23963957,23963957,23938073,23957766,23912189,23931882,23886305,23905998,23860421,23880114,23834537,23854230,23808653,23828346,23782769,23802462,23756885,23776578,23731001,23750694,23705117,23724810,23679233,23698926,23653349,23673042,23627465,23647158,23601581,23621274,23575697,23595390,23549813,23569506,23523929,23543622,23498044,23517738,23472160,23491853,23446276,23465969,23420392,23440085,23394508,23414201,23368623,23388316,23342739,23362432,23316855,23336548,19846216]],[[0],[0,3485860,3317750,3484494,3492051,3484494,3317750,3485860,117057],[419642,3905502,3831519,3904136,3911693,3904136,3907566,3905502,3891057,3901375,3899312,3897248,3895185,3893121,3891057,3888994,520191],[778900,4264760,4190777,4263394,4270951,4263394,4266824,4264761,4262697,4260634,4258570,4256507,4254443,4252380,4250316,4248253,4246189,4244126,4242062,4239998,4237935,4235871,4233807,4231744,862941],[11787694,15273554,15199571,15272188,15279745,15272188,15275618,15273555,15271491,15269428,15267364,15265301,15263237,15261174,15259110,15257047,15254983,15252920,15250856,15248792,15246729,15244665,15242601,15240538,15064028,11695225,8355952,8353888,8351824,8349761,8347697,6563491,3194688],[13108816,16594676,16520693,16593310,16600867,16593310,16596740,16594677,16592613,16590550,16588486,16586423,16584359,16582296,16580232,16578169,16576105,16574042,16571978,16569915,16567851,16565788,16563724,16561661,16559597,16557534,16555470,16553406,16551343,16549279,16547215,16545152,16368642,12999839,9660566,9658502,9656438,9654375,9652311,7868105,4499302],[17307758,20793618,20791555,20792252,20799809,20797746,20795682,20793619,20791556,20789492,20787429,20785365,20783302,20781238,20779175,20777112,20775048,20772985,20770921,20768858,20766794,20764731,20762667,20760604,20758540,20756477,20754413,20752350,20750286,20748223,20746159,20744096,20742032,20739969,20737905,20735841,20733778,20731714,20729650,20727587,20551077,17182274,13843001,13840937,13838873,13836810,13834746,12050540,8681737],[18173027,21658887,21656824,21657521,21665078,21663015,21660951,21658888,21656825,21654761,21652698,21650634,21648571,21646507,21644444,21642381,21640317,21638254,21636190,21634127,21632063,21630000,21627936,21625873,21623809,21621746,21619682,21617619,21615555,21613492,21611428,21609365,21607301,21605238,21603174,21601111,21599047,21596984,21594920,21592857,21590793,21588730,21586666,21584602,21582539,21580475,21578411,21576348,21399838,18031035,14691762,14689698,14687634,14685571,14683507,12899301,9530498],[18517223,22003083,22001020,22001717,22009274,22007211,22005147,22003084,22001021,21998957,21996894,21994830,21992767,21990703,21988640,21986577,21984513,21982450,21980386,21978323,21976259,21974196,21972132,21970069,21968005,21965942,21963878,21961815,21959751,21957688,21955624,21953561,21951497,21949434,21947370,21945307,21943243,21941180,21939116,21937053,21934989,21932926,21930862,21928799,21926735,21924672,21922608,21920545,21918481,21916418,21914354,21912290,21910227,21908163,21906099,21904036,21727526,18358723,15019450,15017386,15015322,15013259,15011195,13226989,9858186]],23653349,21959751⟩,⟨10,16384,(-62),(-48),[9,19,29,39,49,69],[59,79],[[104688,917660,927603,897773,907716,917660,927603,917660,0],[0,812972,2528469,3341441,3437064,4731990,5544962,5554905,5564849],[2911561,3724533,3734476,1628415,0,2662399,6931178,9480874,9490817],[0,2183634,1369186,773444,1395326,3112025,6559369,7918611,7928554],[643508,653452,351576,673339,0,653452,269898,663672,683282],[7515108,7505316,5279657,1833100,0,1855664,5240430,7535272,7554882]],[[17198,930386,940329,740603,920442,930386,940329,930386,0],[0,913188,1826376,2572130,3216694,4129882,4926068,4693456,4945955],[2561042,3474230,2923168,671464,0,2740778,5745915,8400298,8410241],[3899618,3909562,2979176,936533,2801099,1870713,940328,930385,0],[561489,571433,329176,591320,0,572131,287612,592017,582074],[7333290,7343233,5302885,1892189,0,1892189,5271962,7363818,7373761]],[[0],[104688,917660,927603,897773,907716,917660,927603,917660,0],[104688,917660,2633157,3446129,4259101,4836678,5649650,6462622,6472565,6482509,6492452,6462622,6472565,6482509,6492452,6482509,5564849],[3016249,3829221,5544718,6357690,7170662,7983634,8561211,9585562,10398534,12114031,12927003,13739975,14317552,15130524,15943496,15953439,15963383,15973326,15983269,15953439,15963383,15973326,15983269,15973326,15055666],[3016249,5199883,6012855,7728352,8541324,9354296,10167268,10934860,12104087,13463329,14297665,15110637,15923609,16501186,17504173,18673400,20032642,20845614,21658586,22236163,23049135,23862107,23872050,23881994,23891937,23901880,23911823,23881994,23891937,23901880,23911823,23901880,22984220],[3659757,5843391,6656363,8371860,9184832,9997804,10810776,11578368,12747595,14106837,14941173,15754145,16567117,17144694,18147681,19316908,20676150,21489122,22302094,22879671,23692643,24505615,24515559,24525502,24535446,24545389,24555333,24565276,24575219,24585162,24555333,24565276,24575219,24585162,24595105,24565276,24575219,24585162,24595105,24585162,23667502],[11174865,13358499,14171471,15886968,16699940,17512912,18325884,19093476,20262703,21621945,22456281,23269253,24082225,24659802,25662789,26832016,28191258,29004230,29817202,30394779,31207751,32020723,32030667,32040610,32050554,32060497,32070441,32080384,32090327,32100270,32090478,32080384,32090328,32100271,32110215,32120158,32130101,32140044,32110215,32120158,32130101,32140044,32149987,32120158,32130101,32140044,32149987,32140044,31222384]],[[0],[17198,930386,940329,740603,920442,930386,940329,930386,0],[17198,930386,1843574,2756762,3502516,4147080,5060268,5856454,5866397,5876341,5886284,5856454,5866397,5876341,5886284,5876341,4945955],[2578240,3491428,4404616,5317804,6230992,6976746,7621310,8534498,9330684,10243872,11157060,11902814,12547378,13460566,14256752,14266695,14276639,14286582,14296525,14266695,14276639,14286582,14296525,14286582,13356196],[6477858,7391046,8304234,9217422,10130610,10876364,11520928,12434116,13230302,14143490,15056678,15802432,16446996,17360184,18156370,18166314,18176257,18186201,18196144,18206087,18176257,18186201,18196144,18206087,18196144,17265758,17097624,17087681,16157295,15226910,15216967,14286582,13356196],[7039347,7952535,8865723,9778911,10692099,11437853,12082417,12995605,13791791,14704979,15618167,16363921,17008485,17921673,18717859,18727803,18737747,18747690,18757634,18767577,18777521,18787464,18797407,18768275,18778218,18788161,18798104,18788161,18778218,18788161,18798104,18788161,18778218,17847832,17679698,17669755,16739369,15808984,15799041,14868656,13938270],[14372637,15285825,16199013,17112201,18025389,18771143,19415707,20328895,21125081,22038269,22951457,23697211,24341775,25254963,26051149,26061093,26071037,26080980,26090924,26100867,26110811,26120754,26130697,26140640,26111508,26121452,26131395,26141339,26151282,26161225,26171168,26142036,26151979,26161922,26171865,26161922,26151979,26161922,26171865,26161922,26151979,25221593,25053459,25043516,24113130,23182745,23172802,22242417,21312031]],32080384,26111508⟩,⟨11,40960,(-56),(-56),[10,21,32,43,54,65,76],[],[[104688,7848476,8208924,8208924,8208924,8208924,8208924,7848476,0],[0,360448,360448,127954,360448,127954,360448,360448,0],[0,360343,255046,320582,163735,360343,360343,360343,81536],[1006146,451311,39122,1006146,765437,1006146,0,436127,1006146],[104688,1035851,1035851,934428,1035851,934428,1035851,1035851,0],[3512093,3512093,3348253,1015808,0,1053661,3348253,3512093,3512093],[104688,773706,773706,609866,609866,609866,773706,773706,0]],[[17198,7861202,8221650,8221650,8221650,8221650,8221650,7861202,0],[0,360448,360448,127954,360448,127954,360448,360448,0],[496706,839957,839957,839957,0,839957,839957,839957,479509],[884736,785526,0,884736,737679,884736,15113,884736,884736],[17197,1048576,1048576,947153,1048576,947153,1048576,1048576,0],[2748082,2748082,2584242,1019187,0,1004074,2584242,2748082,2748082],[17197,786432,786432,622592,622592,622592,786432,786432,0]],[[0],[104688,7848476,8208924,8208924,8208924,8208924,8208924,7848476,0],[104688,7848476,8208924,8569372,8569372,8569372,8569372,8569372,8569372,8569372,8569372,8569372,8569372,8569372,8208924,7848476,0],[104688,7848476,8208924,8569372,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8929715,8650908,8290460,7930012,81536],[1110834,8854622,9215070,9575518,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9935861,9657054,9296606,8936158,1087682],[1215522,8959310,9890473,10250921,10611369,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10971712,10692905,10332457,9972009,8936158,1087682],[4727615,12471403,13402566,13763014,14123462,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14483805,14204998,13844550,13484102,12448251,4599775],[4832303,12576091,13507254,14176272,14536720,14897168,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,15257511,14978704,14618256,14257808,13484102,12448251,4599775]],[[0],[17198,7861202,8221650,8221650,8221650,8221650,8221650,7861202,0],[17198,7861202,8221650,8582098,8582098,8582098,8582098,8582098,8582098,8582098,8582098,8582098,8582098,8582098,8221650,7861202,0],[513904,8357908,8718356,9078804,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9422055,9061607,8701159,8340711,479509],[1398640,9242644,9603092,9963540,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,10306791,9946343,9585895,9225447,1364245],[1415837,9259841,10291220,10651668,11012116,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,11355367,10994919,10634471,10274023,9225447,1364245],[4163919,12007923,13039302,13399750,13760198,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,14103449,13743001,13382553,13022105,11973529,4112327],[4181116,12025120,13056499,13825734,14186182,14546630,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14889881,14529433,14168985,13808537,13022105,11973529,4112327]],15257511,14889881⟩,⟨12,16384,(-48),(-32),[11,23,35,47],[59,71],[[341688,454999,129236,775686,513542,685573,0,349702,325125],[450561,425984,301090,90113,210977,0,171854,237390,433998],[865150,840573,815996,2494539,2469962,0,2430840,2496376,2692984],[2926037,2827733,2631125,2565589,2541012,0,2541012,2737620,2764034]],[[159482,225926,29318,565617,369009,538493,0,145277,79741],[2963325,2424832,1835008,1245184,706691,458752,262144,65536,0],[3734946,3538338,2948514,1085484,1820197,1281704,0,837157,771621],[4668371,4078547,3488723,0,2491478,2163798,1967190,1770582,1705046]],[[0],[341688,454999,129236,775686,513542,685573,0,349702,325125],[792249,905560,880983,1226247,1201670,1136134,1111557,986663,775686,947540,1013076,1209684,947540,1119571,587092,783700,759123],[1657399,1770710,1746133,3286788,3400099,3375522,3720786,3696209,3671632,3657087,3722623,3919231,3894654,3829118,3804541,3679647,3614110,3640524,3706060,3902668,3640524,3812555,3280076,3476684,3452107],[4583436,4696747,4672170,6212825,6326136,6301559,6646823,6622246,6597669,6583124,6648660,6845268,6820691,6755155,6730578,6632274,6540147,6566561,6656851,6828705,6730401,6738592,6640288,6443681,6378144,6443680,6640288,6666702,6550175,6576589,6214304,6240718,6216141]],[[0],[159482,225926,29318,565617,369009,538493,0,145277,79741],[3122807,3189251,2992643,3528942,3332334,3501818,2963325,3108602,3043066,2504573,1914749,1324925,786432,538493,341885,145277,79741],[6857753,6924197,6727589,7263888,7067280,7236764,7040156,6843548,6778012,6581404,6042911,5453087,4863263,4324770,4076831,3880223,3814687,3618079,3028255,2096546,1899938,1361445,1113506,916898,851362],[11526124,11592568,11395960,11932259,11735651,11905135,11708527,11511919,11446383,11249775,10711282,10121458,9531634,9072882,8745202,8548594,8483058,8286450,7747957,7158133,6568309,6109557,5781877,5585269,5519733,5323125,4733301,3801592,3604984,3066491,2818552,2621944,2556408]],6378145,8483058⟩,⟨13,49152,(-48),(-48),[12,25,38,51,64,77],[],[[104687,7619100,7848476,7750172,7750172,7759865,7848476,7619100,0],[327491,416102,416102,0,406408,327491,416102,416102,336678],[1703425,1792036,1382173,1277952,0,1315805,1358235,1792036,1703425],[1003607,105297,397032,1003607,778417,1003607,357909,0,1003607],[151114,740938,740938,544330,544330,544330,740938,740938,0],[4128598,4128598,3348253,1179648,0,1112204,3348253,4128598,4128598]],[[17197,7631825,7861201,7762897,7762897,7762897,7861201,7631825,0],[298896,384607,384607,0,336678,286303,384607,384607,336678],[1602600,1831976,1363636,1281331,0,1266218,1317600,1831976,1602600],[555211,555211,46036,555211,332568,555211,0,555211,555211],[17197,753664,753664,553938,557056,557056,753664,753664,0],[4134062,4134062,3239602,1183027,0,1167914,3544238,4134062,4134062]],[[0],[104687,7619100,7848476,7750172,7750172,7759865,7848476,7619100,0],[432178,7946591,8175967,8264578,8264578,8166274,8254884,8264578,8264578,8264578,8254884,8175967,8264578,8264578,8185154,7955778,336678],[2135603,9650016,9879392,9968003,10056614,10056614,9958310,10046920,10056614,10056614,10056614,10056614,9968003,10056614,10056614,10056614,10056614,10046920,9968003,10056614,10056614,9977190,9888579,9659203,2040103],[3139210,10653623,10882999,10971610,11060221,11060221,10971610,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,11060221,10980797,11060221,11060221,10980797,10892186,10662810,3043710],[3290324,10804737,11394561,11623937,11712548,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11801159,11721735,11633124,11403748,10662810,3043710],[7418922,14933335,15523159,15752535,15841146,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15929757,15850333,15761722,15532346,14791408,7172308]],[[0],[17197,7631825,7861201,7762897,7762897,7762897,7861201,7631825,0],[316093,7930721,8160097,8245808,8245808,8147504,8197879,8245808,8245808,8245808,8197879,8147504,8245808,8245808,8197879,7968503,336678],[1918693,9533321,9762697,9992073,10077784,10077784,9979480,10029855,10077784,10077784,10077784,10077784,9979480,10077784,10077784,10077784,10077784,10029855,9979480,10077784,10077784,10029855,9800479,9571103,1939278],[2473904,10088532,10317908,10547284,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10632995,10585066,10355690,10126314,2494489],[2491101,10105729,10842196,11071572,11300948,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11386659,11338730,11109354,10879978,10126314,2494489],[6625163,14239791,14976258,15205634,15435010,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15520721,15472792,15243416,15014040,14260376,6628551]],15929757,15520721⟩,⟨14,24576,(-40),(-40),[13,27,41,55,69],[],[[104688,877096,846870,647144,688288,647144,846870,877096,0],[283670,218587,212300,83943,0,30225,158582,188807,229951],[4431088,4400863,3945441,1429655,0,1445747,3806422,4347145,4377370],[264535,166231,193166,94862,0,41144,139448,169673,210817],[782990,741846,393216,98304,0,98304,393216,688128,729272]],[[17198,791690,761465,561738,701014,561738,761465,791690,0],[628795,409779,568345,331059,0,368618,568345,429069,568345],[4377370,4407595,3906352,1461772,0,1484441,3839732,4347145,4377370],[188980,90676,128529,30225,0,30225,128529,158754,128529],[854511,884736,393216,98304,0,98304,393216,824286,854511]],[[0],[104688,877096,846870,647144,688288,647144,846870,877096,0],[388358,1160766,1130540,1089396,1059170,930814,1130540,1160766,1095683,1107047,1076821,877096,1005452,1035678,1076821,1107047,229951],[4819446,5591854,5561629,5531403,5490259,5460033,5561628,5591854,5561629,5538136,5507910,5477684,5436540,5477685,5507911,5538136,5507910,5484417,5454191,5352597,5382823,5423966,5454192,5484417,4607321],[5083981,5856389,5826164,5795938,5754795,5724569,5826163,5856389,5826164,5802671,5772446,5742220,5701076,5742220,5772446,5802671,5772446,5748953,5718727,5688501,5647359,5688502,5718728,5748953,5718727,5695234,5665008,5563414,5593640,5634783,5665009,5695234,4818138],[5866971,6639379,6609154,6578928,6537785,6507559,6609153,6639379,6609154,6585661,6555436,6525210,6484067,6525210,6555436,6585661,6555436,6531943,6501718,6471492,6430349,6471492,6501718,6531943,6501718,6478225,6447999,6417773,6376631,6417774,6448000,6478225,6447999,6424506,6394280,6292686,6322912,6364055,6394281,6424506,5547410]],[[0],[17198,791690,761465,561738,701014,561738,761465,791690,0],[645993,1420485,1390260,1360035,1329810,1190533,1390260,1420485,1329810,1360035,1329810,1130083,1329810,1360035,1329810,1360035,568345],[5023363,5797855,5828080,5797855,5767630,5737405,5767630,5797855,5828080,5797855,5767630,5737405,5707180,5737405,5767630,5797855,5767630,5737405,5707180,5676955,5707180,5737405,5707180,5737405,4945715],[5212343,5986835,6017060,5986835,5956610,5926385,5956610,5986835,6017060,5986835,5956610,5926385,5896160,5926385,5956610,5986835,5956610,5926385,5896160,5865935,5896160,5926385,5956609,5926385,5896159,5865934,5835709,5865934,5896159,5865934,5896159,5865934,5074244],[6066854,6841346,6871571,6901796,6871571,6841346,6811121,6841346,6871571,6901796,6871571,6841346,6811121,6780896,6811121,6841346,6871571,6841346,6811121,6780896,6750671,6780896,6811121,6841346,6811121,6780896,6750671,6720446,6750671,6780896,6811120,6780896,6750670,6720445,6690220,6720445,6750670,6720445,6750670,6720445,5928755]],6430349,6750671⟩,⟨15,32768,(-40),(-40),[14,29,44,74],[59],[[235760,104688,131072,0,131072,0,131072,0,131072],[131072,0,513430,382358,1486485,1355413,1381797,1617557,1486485],[272764,141692,199508,68436,131072,0,131072,0,131072],[1201014,1069942,1132578,491520,0,401407,1059322,928250,1059322]],[[148270,17198,131072,25452,143798,12726,131072,0,131072],[12726,131072,0,113875,257672,126600,1325522,1456594,1325522],[181579,50507,168854,37782,131072,0,131072,0,118346],[1097104,877743,1059322,494899,0,479786,1046597,915525,1033871]],[[0],[235760,104688,131072,0,131072,0,131072,0,131072],[366832,235760,749190,618118,1722245,1591173,1617557,1853317,1722245,1748629,1617557,1748629,1617557,1748629,1617557,1748629,1617557],[639596,508524,1021954,890882,1995009,1863937,1921753,2126081,1995009,2052825,1921753,2021393,1890321,2021393,1890321,2021393,1890321,1948137,1817065,1879701,1748629,1879701,1748629,1879701,1748629],[1840610,1709538,2222968,2091896,3196023,3064951,3127587,3327095,3196023,3258659,3127587,3222407,3091335,3222407,3091335,3222407,3091335,3153971,3022899,3080715,2949643,3080715,2949643,3080715,2949643,3012279,2881207,2939023,2807951,2939023,2807951,2939023,2807951]],[[0],[148270,17198,131072,25452,143798,12726,131072,0,131072],[160996,279342,148270,262145,405942,274870,1473792,1604864,1473792,1587666,1482046,1600392,1469320,1587666,1456594,1587666,1456594],[342575,460921,329850,448196,587521,456449,1655371,1786443,1655371,1773718,1663625,1781971,1650900,1769246,1638174,1769245,1638173,1756520,1625448,1718738,1587666,1718738,1587666,1706012,1574940],[1439679,1558025,1426954,1545300,1684625,1553553,2752475,2883547,2752475,2870822,2760729,2879075,2748004,2866350,2735278,2866349,2735277,2853624,2722552,2815843,2684771,2815842,2684770,2803117,2672045,2790391,2659319,2765335,2634263,2752609,2621537,2739883,2608811]],2949643,2684771⟩,⟨16,32768,(-38),(-24),[15,31,47,63],[79],[[0,33722,0,33722,164794,33722,67444,33722,49651],[97350,131072,0,131072,0,131072,0,33722,164794],[27939,131072,0,131072,0,33722,0,33722,164794],[97350,131072,0,131072,0,131072,0,33722,164794]],[[49186,0,126462,257534,383996,510459,465882,592344,985560],[49186,0,131072,524288,475101,606173,732636,859098,990170],[61248,12062,143134,269596,396058,527130,0,609016,1002232],[49187,0,131072,524288,475102,606174,732637,859099,990171]],[[0],[0,33722,0,33722,164794,33722,67444,33722,49651],[97350,131072,164794,131072,262144,295866,164794,295866,164794,295866,164794,198516,329588,198516,232238,198516,214445],[125289,228422,262144,295866,290083,393216,426938,393216,426938,323805,426938,295866,426938,460660,329588,460660,329588,460660,329588,363310,494382,363310,397032,363310,379239],[222639,325772,359494,393216,426938,490566,524288,558010,524288,558010,524288,558010,524288,558010,591732,558010,591732,558010,591732,460660,591732,625454,591732,625454,494382,625454,494382,528104,659176,528104,561826,528104,544033]],[[0],[49186,0,126462,257534,383996,510459,465882,592344,985560],[98372,49186,180258,573474,524288,655359,781822,908284,1039356,990170,1116632,1509848,1460661,1591733,1718196,1844658,1975730],[159620,110434,241506,634722,585536,716608,843070,969532,1100604,1051418,1182490,1575706,1526520,1657591,1784054,1910516,2041588,1992402,2118864,2512080,2462893,2593965,2720428,2846890,2977962],[208807,159621,290693,683909,634723,765795,1159010,1109824,1240896,1367359,1493821,1624893,1575707,1706779,2099994,2050808,2181880,2308343,2434805,2565877,2516691,2647762,3036368,2987182,3118254,3244717,3371179,3502251,3453065,3584136,3710599,3837061,3968133]],460660,1575707⟩,⟨17,65536,(-32),(-32),[16,33,50,67],[],[[104688,8536604,9282712,9282712,9282712,9282712,9282712,8536604,0],[96038,496891,367029,429447,489334,489334,434473,489334,0],[104688,2351008,2335896,2343452,2179612,2343452,2335896,2343452,0],[277257,269701,7557,269701,269701,262144,0,262144,262144]],[[17198,8549330,9302994,9302994,9295438,9302994,9302994,8549330,0],[17197,619473,564612,619473,619473,627029,572168,619473,0],[17197,2356178,1773910,2348621,2192338,2348621,1773910,2356178,0],[269700,120868,7556,269700,244947,262144,0,120868,252503]],[[0],[104688,8536604,9282712,9282712,9282712,9282712,9282712,8536604,0],[200726,8632642,9378750,9779603,9779603,9779603,9779603,9779603,9772046,9772046,9772046,9772046,9772046,9772046,9282712,8536604,0],[305414,8737330,10983650,11729758,12130611,12130611,12130611,12130611,12130611,12123055,12123055,12123055,12123055,12123055,12123055,12115498,12115498,12115498,12115498,12115498,12115498,11626164,10880056,8536604,0],[582671,9014587,11260907,12007015,12407868,12407868,12407868,12407868,12407868,12400312,12400312,12400312,12400312,12400312,12400312,12392756,12392756,12392756,12392756,12392755,12392755,12385199,12385199,12385199,12385199,12377642,12377642,12377642,12377642,11888308,11142200,8798748,262144]],[[0],[17198,8549330,9302994,9302994,9295438,9302994,9302994,8549330,0],[34395,8566527,9320191,9922467,9922467,9922467,9922467,9930023,9930023,9922467,9930023,9930023,9922467,9922467,9302994,8549330,0],[51592,8583724,10922705,11676369,12278645,12278645,12278645,12278645,12286201,12286201,12278645,12286201,12286201,12278645,12286201,12286201,12278645,12286201,12286201,12278645,12278645,11659172,10905508,8549330,0],[321292,8853424,11192405,11946069,12548345,12548345,12548345,12548345,12555901,12555901,12548345,12555901,12555901,12548345,12555901,12555901,12548345,12555901,12555901,12548345,12555901,12555901,12548345,12548345,12540789,12540789,12538704,12531148,12531148,11911675,11158011,8801833,252503]],12392756,12548345⟩,⟨18,24576,(-32),(-16),[17,35,53],[71],[[141692,175771,274075,372379,209850,308154,196608,98304,0],[700129,798433,0,734209,768288,669984,196789,802367,900671],[372379,274075,162529,64225,98304,0,98304,196608,230687]],[[63233,157843,256147,354451,234390,332694,218365,98304,0],[354451,234390,120061,21757,98304,0,76547,174851,273155],[354451,234390,120061,21757,98304,0,98304,196608,291218]],[[0],[141692,175771,274075,372379,209850,308154,196608,98304,0],[841821,940125,974204,1072508,1170812,1008284,1106588,1140667,1042363,1076442,1174746,1273050,1110521,1208825,1097279,998975,900671],[1214200,1312504,1346583,1444887,1543191,1444887,1478967,1513046,1414742,1448821,1547125,1645429,1547125,1581204,1482900,1371354,1273050,1371354,1469658,1503737,1405433,1439512,1327966,1229662,1131358]],[[0],[63233,157843,256147,354451,234390,332694,218365,98304,0],[417684,512294,610598,708902,588841,687145,572816,452755,354451,430998,529302,627606,507545,605849,491520,371459,273155],[772135,866745,965049,1063353,943292,1041596,927267,807206,708902,807206,905510,1000120,883753,978363,864034,743973,645669,725910,824214,918824,802457,897067,782738,662677,564373]],1273050,708902⟩,⟨19,73728,(-32),(-32),[18,37,56,75],[],[[104688,7619100,7857024,7758720,7731714,7758720,7857024,7619100,0],[184723,161671,134665,63367,184723,0,192279,219285,184723],[104688,1433504,1134154,1425948,1131036,1425948,1134154,1425948,0],[198096,225102,71622,217546,100267,154178,0,177419,248153]],[[17198,7631826,7834196,7735892,7744440,7735892,7834196,7631826,0],[62749,89756,62749,0,70306,0,62749,89756,62749],[17197,1438674,1146880,1431117,1143762,1431117,1146880,1438674,0],[90222,117228,46035,109672,97778,109672,0,117228,90222]],[[0],[104688,7619100,7857024,7758720,7731714,7758720,7857024,7619100,0],[289411,7803823,8041747,8018695,7991689,7943443,8041747,8018695,8049303,8076309,8041747,7950999,8049303,8076309,8041747,7803823,184723],[394099,7908511,9237327,9475251,9452199,9467695,9444643,9475251,9452199,9482807,9509813,9475251,9502257,9482807,9509813,9475251,9502257,9475251,9502257,9475251,9502257,9467695,9229771,7803823,184723],[592195,8106607,9435423,9673347,9700353,9677301,9692797,9673347,9700353,9680903,9707909,9734915,9700353,9727359,9707909,9734915,9700353,9730960,9757966,9727359,9750410,9730960,9757966,9723404,9750410,9723404,9750410,9723404,9750410,9715848,9477924,8051976,432876]],[[0],[17198,7631826,7834196,7735892,7744440,7735892,7834196,7631826,0],[79947,7694575,7896945,7923952,7896945,7834196,7904502,7923952,7896945,7923952,7904502,7834196,7896945,7923952,7896945,7694575,62749],[97144,7711772,9133249,9335619,9362626,9335619,9355069,9343176,9362626,9335619,9362626,9343176,9355069,9343176,9362626,9335619,9362626,9343176,9355069,9335619,9362626,9335619,9133249,7694575,62749],[187366,7801994,9223471,9425841,9452848,9479854,9452847,9472298,9460404,9479854,9452848,9479854,9460404,9472298,9460404,9479854,9452848,9479854,9460404,9472298,9460404,9479854,9452848,9479854,9460404,9472298,9452847,9479854,9452848,9425841,9223471,7784797,152971]],9700353,9452848⟩,⟨20,32768,(-30),(-16),[19,39],[59,79],[[6682239,4978303,3536511,2190341,1439359,709679,390783,131072,0],[6682239,4838218,3536511,2356863,1439359,783999,390783,259711,0]],[[5109374,3911340,3536510,2356862,1053560,783998,390782,131072,0],[5109374,4849664,3670016,2752512,2097152,1179648,442611,131072,0]],[[0],[6682239,4978303,3536511,2190341,1439359,709679,390783,131072,0],[13364478,11660542,10218750,9039102,8121598,7466238,7073022,6941950,6682239,4978303,3536511,2356863,1439359,783999,390783,259711,0]],[[0],[5109374,3911340,3536510,2356862,1053560,783998,390782,131072,0],[10218748,9959038,8779390,8386174,7206526,6289022,5633662,5240446,5109374,4849664,3670016,2752512,2097152,1179648,442611,131072,0]],259711,5109374⟩,⟨21,49152,(-24),(-24),[20,41,62],[],[[733033,536425,339817,0,196608,0,312597,509205,628345],[733033,536425,302813,106205,159604,0,312597,509205,591341],[573429,626828,393216,196608,0,119140,315748,512356,431737]],[[629438,463484,297530,0,193229,27275,287460,463484,612241],[602163,436209,239601,37782,119918,0,260186,456794,538930],[482245,559170,362562,165954,0,128172,324780,521388,419012]],[[0],[733033,536425,339817,0,196608,0,312597,509205,628345],[1466066,1269458,1072850,876242,929641,733033,1045630,1242238,1361378,1164770,931158,734550,787949,821802,1018410,1137550,1219686],[2039495,2092894,1896286,1699678,1503070,1585206,1781814,1978422,1934807,1988206,1791598,1557986,1361378,1557986,1754594,1873734,1793115,1846514,1612902,1416294,1334158,1530766,1649906,1732042,1651423]],[[0],[629438,463484,297530,0,193229,27275,287460,463484,612241],[1231601,1065647,899693,733739,795392,629438,889624,1086232,1214404,1048450,851842,650023,732159,744254,920278,1069035,1151171],[1713846,1790771,1624817,1458863,1292909,1359773,1556381,1752989,1696649,1773574,1607620,1411012,1214404,1411012,1607620,1735792,1633416,1710341,1513733,1317125,1265642,1441666,1590423,1672559,1570183]],1361378,1214404⟩,⟨22,40960,(-24),(-24),[21,43,65],[],[[501436,545537,348022,184182,0,184182,348022,545537,411323],[519330,451468,253953,90113,134214,0,163840,361355,495568],[987088,852875,655360,163840,0,163840,631598,829113,896975]],[[401221,429217,231702,67862,0,67862,231702,429217,386108],[444329,376467,178953,15113,43109,0,163840,277257,404463],[904800,861692,655360,163840,0,163840,609324,821825,889688]],[[0],[501436,545537,348022,184182,0,184182,348022,545537,411323],[1020766,1064867,997005,799490,635650,703512,867352,1064867,997005,1041105,843590,679751,545537,709377,906892,1041105,906891],[2007854,2051955,1984093,1849880,1652365,1690600,1854440,2051955,1984093,2028193,1893980,1696465,1532626,1696465,1893980,2028193,1893980,1938080,1740565,1576726,1538490,1736005,1870218,1938080,1803866]],[[0],[401221,429217,231702,67862,0,67862,231702,429217,386108],[845550,873546,805684,608170,444330,512191,676031,873546,830437,833680,636165,472326,429217,593057,706474,833680,790571],[1750350,1778346,1735238,1667376,1469862,1416991,1580831,1778346,1735238,1763234,1695372,1497858,1334018,1497857,1695371,1763234,1720125,1723368,1525853,1362014,1414882,1528299,1655505,1723368,1680259]],1532626,1334018⟩,⟨23,90112,(-24),(-24),[22,45,68],[],[[104687,8307228,8787825,8842438,8700444,8842438,8787825,8307228,0],[104688,3719708,3585270,3639883,3665095,3632327,3577713,3719708,0],[104688,2121632,1979638,2034251,1837643,2034251,1739339,2114076,0]],[[17197,8319953,8800551,8855164,8713169,8855164,8800551,8319953,0],[17198,3732434,3590439,3645053,3677821,3645053,3590439,3732434,0],[17197,2126802,1984807,2039420,1850369,2039420,1766354,2126802,0]],[[0],[104687,8307228,8787825,8842438,8700444,8842438,8787825,8307228,0],[209375,8411916,12026936,12507533,12562146,12427708,12562146,12507533,12482321,12507533,12562146,12420152,12562146,12507533,12026936,8307228,0],[314063,8516604,12131624,14148568,14629165,14683778,14549340,14683778,14629165,14603953,14629165,14683778,14541784,14683778,14629165,14596397,14621609,14676222,14541784,14676222,14621609,14141012,12026936,8307228,0]],[[0],[17197,8319953,8800551,8855164,8713169,8855164,8800551,8319953,0],[34395,8337151,12052387,12532985,12587598,12445604,12587598,12532985,12500217,12532985,12587598,12445604,12587598,12532985,12052387,8319953,0],[51592,8354348,12069584,14179189,14659787,14714400,14572406,14714400,14659787,14627019,14659787,14714400,14572406,14714400,14659787,14627019,14659787,14714400,14572406,14714400,14659787,14179189,12052387,8319953,0]],14541784,14572406⟩,⟨24,32768,(-24),(-8),[23,47],[71],[[2097152,1179648,524288,131072,0,131072,524288,917504,1572864],[2097152,1179648,524288,131072,0,131072,524288,1179648,1572864]],[[0,655360,262144,131072,262144,655360,1310720,1966080,2883584],[0,655360,262144,131072,262144,655360,1310720,1966080,2883584]],[[0],[2097152,1179648,524288,131072,0,131072,524288,917504,1572864],[4194304,3276800,2621440,2228224,2097152,2228224,2621440,3276800,3670016,2752512,2097152,1703936,1572864,1703936,2097152,2752512,3145728]],[[0],[0,655360,262144,131072,262144,655360,1310720,1966080,2883584],[0,655360,1310720,917504,786432,917504,1310720,1966080,2883584,3538944,3145728,3014656,3145728,3538944,4194304,4849664,5767168]],1572864,786432⟩,⟨25,81920,(-24),(-24),[24,49,74],[],[[104688,1662881,1335201,1549788,1287644,1549788,1327644,1655324,0],[431217,209073,375237,47557,262144,0,327680,105537,367681],[758896,496752,711339,327680,0,327680,655360,433217,655360]],[[17197,1672521,1344841,1554956,1300368,1554956,1340369,1668049,0],[360990,133678,327680,0,210115,4076,323208,113093,323208],[684593,478555,688670,327680,0,327680,655360,440773,668085]],[[0],[104688,1662881,1335201,1549788,1287644,1549788,1327644,1655324,0],[535905,2094098,1871954,2038118,1758861,1981005,1758861,2086541,1864397,2030562,1702882,1917469,1655325,1983004,1760861,2023005,367681],[1294801,2852994,2630850,2805437,2583293,2749457,2517757,2845437,2623293,2797880,2575736,2741901,2414222,2741901,2519758,2781901,2519757,2734344,2358242,2638364,2416221,2678365,2456222,2678365,1023041]],[[0],[17197,1672521,1344841,1554956,1300368,1554956,1340369,1668049,0],[378187,2033511,1806199,2000201,1688634,1915946,1701359,2029039,1801727,1995729,1668049,1878164,1672125,1991257,1781142,1991257,323208],[1062780,2718104,2512066,2722181,2494869,2688871,2394501,2713632,2507594,2717709,2490397,2684399,2356719,2684399,2469812,2697124,2469812,2679927,2336134,2646617,2436502,2659342,2449227,2659342,991293]],2414222,2356719⟩,⟨26,49152,(-24),(-24),[25,51,77],[],[[1283857,1181367,591543,394935,316207,0,591543,1181367,1169982],[901299,798809,299098,102490,0,12377,208985,798809,877537],[1454984,1376256,786432,196608,0,196608,762670,1352494,1364871]],[[1115337,1087848,498024,301416,289039,0,498024,1087848,1060358],[826298,798809,208985,27489,0,12377,208985,798809,786432],[1363880,1376256,786432,196608,0,196608,435761,1336390,1348767]],[[0],[1283857,1181367,591543,394935,316207,0,591543,1181367,1169982],[2185156,2082666,1980176,1480465,1283857,1296234,1492842,2082666,2161394,2058904,1469080,1272472,1193744,1390352,1980176,2058904,2047519],[3640140,3561412,3458922,3356432,2856721,2751218,2947826,3537650,3616378,3537650,3435160,2845336,2648728,2845336,3435160,3513888,3526265,3423775,2833951,2637343,2742846,3332670,3411398,3423775,3412390]],[[0],[1115337,1087848,498024,301416,289039,0,498024,1087848,1060358],[1941635,1914146,1886657,1296833,1115337,1127714,1324322,1914146,1901769,1874280,1284456,1087848,1100225,1296833,1886657,1874280,1846790],[3305515,3317891,3290402,3262913,2673089,2491594,2688202,3278026,3290402,3278025,3250536,2660712,2464105,2660713,3250537,3262913,3250536,3223047,2633223,2436615,2633223,3223047,3235424,3223047,3195557]],2648728,2464105⟩,⟨27,73728,(-24),(-24),[26,53,80],[],[[419836,299665,270003,41560,120171,0,294912,391043,469654],[299665,378275,149832,120170,0,78610,174741,469653,349483],[419835,287507,152623,41560,120170,0,178507,391043,469654]],[[401907,242963,280426,10986,158944,0,280081,253260,401218],[242963,390921,121481,158944,0,147958,121137,401217,242274],[401907,240879,280426,10986,158944,0,280081,253260,401218]],[[0],[419836,299665,270003,41560,120171,0,294912,391043,469654],[719501,798111,677940,648278,419836,498446,594577,889489,769319,847929,619486,589824,469654,764565,860696,939307,819137],[1139336,1217946,1097775,1068113,935785,918281,1014412,1309324,1189155,1267765,1147594,1117932,889490,1184400,1280532,1359143,1238973,1317583,1089140,1059478,1155608,1251739,1330350,1408961,1288791]],[[0],[401907,242963,280426,10986,158944,0,280081,253260,401218],[644870,792828,633884,671347,401907,549865,523044,803124,644181,792139,522700,560162,401218,681298,654477,802435,643492],[1046777,1194735,1035791,1073254,914310,951773,924951,1205031,1046088,1194046,1035102,1072565,803126,1083205,1056384,1204342,1045399,1193357,923918,961380,934558,1082516,1055695,1203653,1044710]],889490,803126⟩,⟨28,49152,(-16),(-16),[27,55],[],[[191510,272125,468733,457109,16764,457109,393216,196608,0],[468733,272125,75517,11624,208232,11624,0,196608,277223]],[[19290,215898,367882,564490,367882,518455,321847,196608,0],[564490,367882,242643,46035,196608,0,196608,348592,545200]],[[0],[191510,272125,468733,457109,16764,457109,393216,196608,0],[660243,740858,937466,925842,729234,925842,861949,665341,468733,665341,745956,734332,653717,734332,670439,473831,277223]],[[0],[19290,215898,367882,564490,367882,518455,321847,196608,0],[583780,780388,932372,1128980,932372,1082945,886337,761098,564490,761098,913082,1109690,913082,1063655,867047,741808,545200]],468733,564490⟩,⟨29,114688,(-16),(-16),[28,57],[],[[104688,9454108,10666524,11125276,11059740,11125276,10666524,10207772,0],[0,4761900,4303148,3844396,3909932,3844396,4303148,4761900,5974316]],[[10679250,9466834,10679250,11138002,11072466,11138002,10679250,10220498,0],[0,4862116,4403364,3944612,4010148,3944612,4403364,4862116,4403364]],[[0],[104688,9454108,10666524,11125276,11059740,11125276,10666524,10207772,0],[104688,9454108,14216008,15428424,15887176,15821640,15887176,15428424,14969672,15428424,16640840,17099592,17034056,17099592,16640840,16182088,5974316]],[[0],[10679250,9466834,10679250,11138002,11072466,11138002,10679250,10220498,0],[10679250,15541366,15082614,15541366,16000118,15934582,16000118,15541366,15082614,15541366,16000118,15934582,16000118,15541366,15082614,14623862,4403364]],14969672,15082614⟩,⟨30,32768,(-16),(-16),[29],[59],[[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[0],[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],[[0],[8388608,6422528,4718592,3276800,2097152,1179648,524288,131072,0]],0,0⟩,⟨31,122880,(-16),(-16),[30,61],[],[[0,9283884,9775404,10266924,10135852,10266924,9775404,9283884,9775404],[0,4303148,3811628,3320108,3451180,3320108,3811628,4303148,4794668]],[[9892818,9401298,9892818,10384338,10253266,10384338,9892818,9401298,0],[1474560,983040,491520,0,131072,0,491520,983040,491520]],[[0],[0,9283884,9775404,10266924,10135852,10266924,9775404,9283884,9775404],[0,9283884,13587032,14078552,14570072,14439000,14570072,14078552,13587032,14078552,14570072,15061592,14930520,15061592,14570072,14078552,14570072]],[[0],[9892818,9401298,9892818,10384338,10253266,10384338,9892818,9401298,0],[11367378,10875858,11367378,11858898,11727826,11858898,11367378,10875858,10384338,10875858,11367378,11236306,11367378,10875858,10384338,9892818,491520]],13587032,10384338⟩,⟨32,65536,(-16),(-16),[31,63],[],[[180015,7947,270091,148681,255176,58568,140856,0,88809],[181282,270091,129235,211523,14915,121410,0,262144,90076]],[[980851,1032426,770282,508138,612086,411139,148995,173327,0],[1032426,859099,883431,621287,420340,524288,262144,0,51575]],[[0],[180015,7947,270091,148681,255176,58568,140856,0,88809],[361297,450106,451373,540182,436458,525267,384411,466699,270091,532235,410825,517320,345252,403000,262144,350953,178885]],[[0],[980851,1032426,770282,508138,612086,411139,148995,173327,0],[2013277,2064852,1891525,1915857,1653713,1505139,1556714,1294570,1032426,1136374,935427,673283,697615,524288,262144,224902,51575]],270091,1032426⟩,⟨33,81920,(-16),(-16),[32,65],[],[[105297,432977,760657,1743697,1966080,1638400,655360,327680,0],[1966080,1638400,655360,327680,0,222383,550063,1533103,1860783]],[[0,327680,655360,1638400,2621440,1638400,655360,327680,0],[2621440,2293760,1310720,327680,0,327680,1310720,2293760,2621440]],[[0],[105297,432977,760657,1743697,1966080,1638400,655360,327680,0],[2071377,2399057,2726737,3709777,3932160,3604480,3276800,2293760,1966080,2293760,3276800,3604480,3826863,3499183,2516143,2188463,1860783]],[[0],[0,327680,655360,1638400,2621440,1638400,655360,327680,0],[2621440,2949120,3276800,4259840,5242880,4915200,3932160,2949120,2621440,2949120,3932160,4915200,5242880,4259840,3276800,2949120,2621440]],1966080,2621440⟩,⟨34,65536,(-16),(-16),[33,67],[],[[8649,270793,591732,329588,400772,269700,524288,262144,0],[591732,329588,67444,322032,190960,262144,0,262144,583083]],[[0,262144,524288,262144,283359,254588,516732,262144,0],[524288,262144,7556,269700,240929,262144,0,262144,524288]],[[0],[8649,270793,591732,329588,400772,269700,524288,262144,0],[600381,862525,1183464,921320,992504,913764,1116020,853876,591732,853876,1174815,912671,983855,852783,1107371,845227,583083]],[[0],[0,262144,524288,262144,283359,254588,516732,262144,0],[524288,786432,1048576,786432,807647,793988,1041020,786432,524288,786432,1048576,786432,807647,778876,1041020,786432,524288]],591732,524288⟩,⟨35,98304,(-16),(-16),[34,69],[],[[105297,498513,891729,1284945,1098541,1194937,786432,393216,0],[1284945,891729,483224,90008,186404,0,393216,786432,1179648]],[[0,393216,786432,1261288,1094069,1246176,786432,393216,0],[1261288,868072,408328,15112,167219,0,393216,868072,1261288]],[[0],[105297,498513,891729,1284945,1098541,1194937,786432,393216,0],[1390242,1783458,2176674,2569890,2383486,2479882,2086666,1678161,1284945,1678161,2071377,2464593,2278189,2374585,1966080,1572864,1179648]],[[0],[0,393216,786432,1261288,1094069,1246176,786432,393216,0],[1261288,1654504,2047720,2522576,2355357,2507464,2114248,1654504,1261288,1654504,2129360,2522576,2355357,2507464,2047720,1654504,1261288]],1284945,1261288⟩,⟨36,49152,(-16),0,[35],[71],[[12582912,9633792,7077888,4915200,3145728,1769472,786432,196608,0]],[[0,196608,786432,1769472,3145728,4915200,7077888,9633792,12582912]],[[0],[12582912,9633792,7077888,4915200,3145728,1769472,786432,196608,0]],[[0],[0,196608,786432,1769472,3145728,4915200,7077888,9633792,12582912]],0,0⟩,⟨37,147456,(-16),(-16),[36,73],[],[[0,7514412,8104236,8300844,8366380,8300844,8104236,7514412,8104236],[0,2926892,2337068,2140460,2074924,2140460,2337068,2926892,3516716]],[[8221650,7631826,8221650,8418258,8483794,8418258,8221650,7631826,0],[0,3027108,2437284,2240676,2175140,2240676,2437284,3027108,2437284]],[[0],[0,7514412,8104236,8300844,8366380,8300844,8104236,7514412,8104236],[0,7514412,10441304,11031128,11227736,11293272,11227736,11031128,10441304,11031128,11620952,11817560,11883096,11817560,11620952,11031128,11620952]],[[0],[8221650,7631826,8221650,8418258,8483794,8418258,8221650,7631826,0],[8221650,11248758,10658934,11248758,11445366,11510902,11445366,11248758,10658934,11248758,11445366,11510902,11445366,11248758,10658934,10069110,2437284]],10441304,10658934⟩,⟨38,73728,(-16),(-16),[37,75],[],[[104688,352526,647438,352526,558851,348449,589824,294912,0],[647438,352526,57614,298989,88587,294912,0,294912,542750]],[[17197,294912,589824,310024,564020,294912,589824,294912,0],[589824,294912,0,294912,25804,279800,0,294912,572627]],[[0],[104688,352526,647438,352526,558851,348449,589824,294912,0],[752126,999964,1294876,999964,1206289,995887,1237262,942350,647438,942350,1190188,895276,1101601,891199,1132574,837662,542750]],[[0],[17197,294912,589824,310024,564020,294912,589824,294912,0],[607021,884736,1179648,899848,1153844,884736,1179648,884736,589824,884736,1162451,882651,1136647,884736,1162451,867539,572627]],647438,589824⟩,⟨39,98304,(-16),(-16),[38,77],[],[[105297,498513,891729,2071377,3251025,1966080,786432,393216,0],[3251025,2857809,1572864,393216,0,393216,1572864,2752512,3145728]],[[0,393216,786432,1966080,3145728,1966080,786432,393216,0],[3145728,2752512,1572864,393216,0,393216,1572864,2752512,3145728]],[[0],[105297,498513,891729,2071377,3251025,1966080,786432,393216,0],[3356322,3749538,4142754,5322402,6502050,6108834,4823889,3644241,3251025,3644241,4823889,6003537,6396753,5111808,3932160,3538944,3145728]],[[0],[0,393216,786432,1966080,3145728,1966080,786432,393216,0],[3145728,3538944,3932160,5111808,6291456,5898240,4718592,3538944,3145728,3538944,4718592,5898240,6291456,5111808,3932160,3538944,3145728]],3251025,3145728⟩,⟨40,65536,(-14),0,[39],[79],[[12845056,9437184,6553600,4194304,2359296,1048576,262144,0,262144]],[[0,262144,1048576,2359296,4194304,6553600,9437184,12845056,16777216]],[[0],[12845056,9437184,6553600,4194304,2359296,1048576,262144,0,262144]],[[0],[0,262144,1048576,2359296,4194304,6553600,9437184,12845056,16777216]],0,0⟩]
set_option maxRecDepth 200000 in
private def h1_17_menus1 : List (List (Nat × Nat)) := [[],[],[],[],[],[],[],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(0,1),(8,0)],[(9,0)],[(1,1),(10,0)],[(11,0)],[(2,1),(12,0)],[(13,0)],[(3,1),(14,0)],[(15,0)],[(0,2),(4,1),(16,0)],[(17,0)],[(5,1),(18,0)],[(1,2),(19,0)],[(6,1),(20,0)],[(21,0)],[(2,2),(7,1),(22,0)],[(23,0)],[(0,3),(8,1),(24,0)],[(3,2),(25,0)],[(9,1),(26,0)],[(27,0)],[(1,3),(4,2),(10,1),(28,0)],[(29,0)],[(11,1),(30,0)],[(5,2),(31,0)],[(0,4),(2,3),(12,1),(32,0)],[],[(6,2),(13,1)],[],[(3,3),(14,1)],[(1,4),(7,2)],[(15,1)],[],[(0,5),(4,3),(8,2),(16,1)],[],[(2,4),(17,1)],[(9,2)],[(5,3),(18,1)],[],[(1,5),(10,2),(19,1)],[(3,4)],[(0,6),(6,3),(20,1)],[(11,2)],[(21,1)],[],[],[],[(23,1)],[(1,6),(13,2)],[(0,7),(8,3),(24,1)],[(5,4)],[(3,5),(14,2),(25,1)],[],[(9,3),(26,1)],[(15,2)],[(2,5),(6,4),(27,1)],[],[],[],[(29,1)],[(7,3),(17,2)],[(11,3),(30,1)],[(3,6)],[(5,5),(18,2),(31,1)],[],[],[(1,7),(19,2)]]
set_option maxRecDepth 200000 in
private def h1_17_domL : List (List Nat) := [[22,30,31,32,38,39,40,41,42,48,49,50,58],[21,22,23,29,33,38,42,47,51,57,58,59],[21,22,23,29,33,38,42,47,51,57,58,59],[13,20,24,37,43,56,60,67],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[12,13,14,28,34,37,43,46,52,66,67,68],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[4,12,13,14,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,66,67,68,76],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,75,76],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,75,76,77],[4,13,20,21,22,23,24,29,33,36,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[1,2,3,4,5,6,7,9,18,26,27,35,36,44,45,53,54,62,63,71,73,74,75,76,77,78,79],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[4,13,20,21,22,23,24,29,33,37,38,42,44,47,51,56,57,58,59,60,76],[1,2,6,7,9,26,35,44,53,62,71,73,74,75,76,77,78,79,80],[4,20,21,22,23,24,29,33,38,42,44,47,51,56,57,58,59,60],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[3,4,5,10,11,15,16,19,25,27,35,36,44,45,53,55,61,64,65,69,70,75,76,77],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[3,4,5,10,16,27,35,36,44,45,53,64,70,75,76,77],[1,2,3,4,5,6,7,9,18,27,36,45,54,63,72,73,74,75,76,77,78,79,80],[4,13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[9,18,27,36,45,54,63,73,74,75,76,77,78,79,80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,9,18,26,27,35,36,44,45,53,54,62,63,71,73,74,75,76,77,78,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,18,26,27,35,36,44,45,53,54,62,64,65,69,70,74,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[4,12,13,14,20,24,28,34,36,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,9,18,27,36,45,54,63,72,73,74,75,76,77,78,79,80],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[4,11,12,13,14,15,20,24,28,34,36,37,43,44,46,52,56,60,65,66,67,68,69,76],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,2,3,4,5,6,7,9,18,26,27,35,36,44,45,53,54,62,63,71,73,74,75,76,77,78,79],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,6,7,9,18,26,27,35,36,44,45,53,54,62,63,71,73,74,75,76,77,78,79],[4,11,12,13,14,15,19,20,24,25,28,34,36,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[4,12,13,14,20,24,28,34,36,37,43,46,52,56,60,66,67,68],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,12,13,14,20,24,28,34,37,43,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,6,7,9,18,26,27,35,36,44,45,53,54,62,63,71,73,74,75,76,77,78,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[3,4,5,10,16,19,25,27,35,36,44,45,53,55,61,64,65,69,70,75,76,77],[4,12,13,14,15,24,28,34,36,37,43,44,46,52,55,56,60,61,66,67,68,69,76],[1,2,3,4,5,6,7,9,18,26,27,35,36,44,45,53,54,62,63,71,73,74,75,76,77,78,79,80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[22,30,31,32,38,39,40,41,42,48,49,50,58],[4,12,13,14,20,24,28,34,36,37,43,46,52,56,60,66,67,68],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,62,64,70,74,75,76,77,78],[4,11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[1,2,3,4,5,6,7,9,18,26,27,35,36,44,45,53,54,62,63,71,73,74,75,76,77,78,79],[22,30,31,32,38,39,40,41,42,48,49,50,58],[17],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77]]
private def h1_17_domMs : List Nat := [290209229724188672,1011203535898935296,1011203535898935296,148798940621870997504,2236182634561536000,516513416983219302400,2236182634561536000,76077944011463377580048,76075602139657110843408,114335266232304793081872,75707673887732998873104,586777121001123157967996,75707673887732998873104,76556334369347631372304,265082063271091549800504,265082063271091549800504,75707673887732998873104,586777121001123157967996,75707673887732998873104,586777121001123157967872,265082063271091549800504,265450993684133439920144,75707673887732998873104,1201856132022857592210174,76705133309969502369808,265451002726551560706104,265082063271091549800504,586777121001123157967996,75560099926278509961232,2410772710215798176613062,2236200226747580432,586777121001123157967996,266281101635882670722104,76556334369347631372304,265651570465570279195704,2413138514168077294502654,149521926700875653136,265082063271091549800504,586777121001123157967996,2408416147685207649288704,290209229724188672,1201856132022857592210174,290209229724188672,587404310299629282757756,586777121001123157967996,76075602139657110843408,290209229724188672,2413138514168077294502654,2236182634561536000,586777121001123157967996,76702791438163235633168,586777121001123157967996,290209229724188672,1201856132022857592210174,76556334369347631372304,1201856132022857592210174,76705133309969502369808,517738396150601379856,290209229724188672,1,290209229724188672,517738396081881903120,586777121001123157967996,586777121001123157967996,76556334369347631372304,1201856132022857592210174,290209229724188672,266281101635882670687288,76668239821822048137232,2410781951637486766916350,290209229724188672,256,290209229724188672,517738396150601379856,586777121001123157967996,586777121001123157967996,76556334369347631372304,1201856132022857592210174,290209229724188672,131072,265082063271091549800504]
private def h1_17_rows2 : List Int := [-1280,0,490,1728,890,4608,970,2481,264,5084,-6935,11331,-6498,5187,8231,7835,-8230,13439,-6497,10276,7965,5543,-3416,17440,4007,6816,8520,13620,-4696,16770,-4185,11806,8633,5247,10778,15319,-2649,6725,9480,9653,-1280,20356,-1280,10185,14515,1703,-1280,19378,970,13185,2142,12065,-1280,20021,4780,16304,3679,432,-1280,114944,-1280,1064,14943,11952,5227,21270,-1280,9871,3495,17460,-1280,110336,-1280,2480,15916,11917,5259,23155,-1280,80200,8644]
private def h1_17_cols2 : List Int := [0,43767,30793,24196,22104,24196,30817,43780,0,43808,26418,16561,11472,9934,11472,16561,26418,0,30860,16561,8576,4910,3872,4910,8576,16561,30910,24196,11472,4910,2576,1928,2576,4910,11472,24202,22224,9934,3872,1928,1280,1928,3872,9962,22233,24262,11472,4910,2576,1928,2576,4910,11472,24268,30925,16561,8576,4910,3872,4910,8576,16561,30975,44035,26507,16561,11472,9962,11472,16562,26518,43935,64431,43931,30944,24219,22228,24227,30975,43935,63899]
set_option maxRecDepth 200000 in
private def h1_17_bands2 : List BandAny := [.b1 6 4 (-104) (-88) [5,11,17,23,29,35,41,47,53,65,77] [59,71] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0,.b1 7 12 (-88) (-88) [6,13,20,27,34,41,48,55,62,69,76] [] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0,.b1 8 8 (-78) (-48) [7,15,23,31,39,47,55,63] [71,79] [[124,1084,1060,1084,1015,1084,1060,1084,0],[19,0,19,82,82,58,82,58,71],[1344,1325,1529,565,0,565,1529,1505,1529],[221,221,94,221,0,221,62,221,221],[0,960,1412,972,2734,3694,5453,6640,6640],[3673,4035,2831,823,0,813,2742,4035,4035],[990,794,990,35,990,0,990,774,990],[32,32,32,32,0,32,0,32,32]] [[8,1043,747,1043,1019,1043,747,1043,0],[566,542,462,497,443,309,285,142,0],[1396,1345,1396,608,0,473,1396,1372,1396],[131,155,131,155,0,155,30,155,131],[3807,3783,2783,1323,367,1328,1186,1044,0],[4578,4233,2747,854,0,953,2938,4450,4578],[1510,1310,1510,553,0,570,1510,1322,1510],[101,125,101,125,93,125,0,125,101]] [[0],[124,1084,1060,1084,1015,1084,1060,1084,0],[143,1103,1084,1103,1166,1166,1166,1166,1166,1166,1166,1166,1142,1166,1142,1155,71],[1487,2447,2428,2632,2613,2632,2695,2695,2695,2695,2695,2695,2695,2695,2695,2695,2695,2695,2695,2695,2671,2695,2671,2684,1600],[1708,2668,2668,2853,2853,2853,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2916,2905,2905,1821],[1708,2668,3628,4080,4442,5402,7161,8348,9308,9308,9493,9493,9493,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9556,9545,9545,8461],[5381,6341,7301,7753,8115,9075,10834,12021,12981,13343,13343,13528,13528,13528,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13591,13580,13580,12496],[6371,7331,8291,8743,9105,10065,11824,13011,13971,14333,14333,14518,14518,14518,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14581,14570,14570,13486],[6403,7363,8323,8775,9137,10097,11856,13043,14003,14365,14365,14550,14550,14550,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14613,14602,14602,13518]] [[0],[8,1043,747,1043,1019,1043,747,1043,0],[574,1609,1585,1609,1585,1609,1585,1609,1585,1505,1540,1486,1352,1328,1185,1043,0],[1970,3005,2981,3005,2981,3005,2981,3005,2981,3005,2981,3005,2981,3005,2981,3005,2981,2912,2936,2882,2748,2724,2581,2439,1396],[2101,3136,3160,3136,3160,3136,3160,3136,3160,3136,3160,3136,3160,3136,3160,3136,3160,3136,3160,3136,3160,3136,3160,3136,3112,3091,3067,3013,2879,2855,2712,2570,1527],[5908,6943,6967,6943,6967,6943,6967,6943,6967,6943,6967,6943,6967,6943,6967,6943,6967,6943,6967,6943,6967,6943,6967,6943,6919,6898,6874,6850,6796,6662,6638,6495,6353,5353,4310,4041,3899,3756,3614,2571,1527],[10486,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11545,11521,11497,11476,11452,11428,11374,11240,11216,11073,10931,9931,8888,8619,8477,8334,8192,7149,6105],[11996,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13055,13031,13007,12986,12962,12938,12884,12750,12726,12583,12441,11441,10398,10129,9987,9844,9702,8659,7615],[12097,13132,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13180,13156,13132,13111,13087,13063,13039,12985,12851,12827,12684,12542,11542,10499,10230,10088,9945,9803,8760,7716]] 14613 13156,.b1 9 12 (-72) (-56) [8,17,26,35,44,53,62,80] [71] [[124,1710,1686,1697,1695,1697,1686,1688,0],[29,2,20,13,15,4,6,0,2],[73,12,8,58,60,49,51,0,46],[579,555,570,0,565,555,557,551,630],[656,603,647,387,0,373,633,627,629],[115,104,106,100,102,90,0,86,88],[48,0,44,33,35,23,30,19,21],[48,0,39,33,35,24,26,15,21]] [[9,1715,1570,1696,1701,1696,1570,1687,0],[38,33,28,23,18,14,9,4,0],[174,33,0,160,155,150,146,141,136],[617,613,608,603,598,594,589,584,0],[669,533,660,416,0,410,641,533,630],[38,33,29,24,19,14,10,5,0],[48,0,39,34,29,24,20,15,10],[63,15,0,48,44,39,34,29,25]] [[0],[124,1710,1686,1697,1695,1697,1686,1688,0],[153,1739,1715,1730,1724,1726,1715,1717,1710,1712,1701,1703,1697,1699,1688,1690,2],[226,1812,1788,1803,1797,1799,1788,1790,1784,1786,1775,1777,1770,1772,1761,1763,1757,1759,1748,1750,1743,1745,1734,1736,48],[805,2391,2367,2382,2376,2378,2367,2369,2363,2442,2418,2433,2427,2429,2418,2420,2414,2416,2405,2407,2400,2402,2391,2393,2387,2389,2378,2380,2373,2375,2364,2366,678],[1461,3047,3023,3038,3032,3034,3023,3025,3019,3098,3074,3089,3083,3085,3074,3076,3070,3072,3061,3063,3056,3058,3047,3049,3043,3045,3034,3036,3029,3031,3020,3022,3016,3018,3007,3009,3002,3004,2993,2995,1307],[1576,3162,3151,3153,3147,3149,3138,3140,3134,3213,3202,3204,3198,3200,3189,3191,3185,3187,3176,3178,3172,3174,3163,3165,3158,3160,3149,3151,3145,3147,3136,3138,3131,3133,3122,3124,3118,3120,3109,3111,3104,3106,3095,3097,3090,3092,3081,3083,1395],[1624,3210,3199,3206,3195,3197,3191,3193,3182,3261,3250,3257,3246,3248,3242,3244,3233,3235,3229,3231,3220,3222,3216,3218,3207,3209,3202,3204,3193,3195,3189,3191,3180,3182,3175,3177,3166,3168,3162,3164,3153,3155,3148,3150,3139,3141,3134,3136,3125,3127,3120,3122,3111,3113,3102,3104,1416],[1672,3258,3247,3254,3243,3245,3239,3241,3230,3309,3298,3305,3294,3296,3290,3292,3281,3283,3277,3279,3268,3270,3264,3266,3255,3257,3251,3253,3242,3244,3237,3239,3228,3230,3224,3226,3215,3217,3210,3212,3201,3203,3197,3199,3188,3190,3183,3185,3174,3176,3169,3171,3160,3162,3155,3157,3146,3148,3141,3143,3132,3134,3123,3125,1437]] [[0],[9,1715,1570,1696,1701,1696,1570,1687,0],[47,1753,1748,1743,1739,1734,1729,1725,1720,1715,1710,1705,1701,1696,1691,1687,0],[221,1927,1922,1917,1913,1908,1903,1899,1894,1889,1885,1880,1875,1871,1866,1861,1856,1851,1847,1842,1837,1833,1828,1823,136],[838,2544,2540,2535,2530,2526,2521,2516,2512,2507,2502,2498,2493,2488,2484,2479,2474,2469,2465,2460,2455,2450,2446,2441,2436,2431,2427,2422,2417,2412,2407,1823,136],[1507,3213,3209,3204,3200,3195,3190,3186,3181,3176,3172,3167,3162,3158,3153,3148,3144,3139,3134,3129,3125,3120,3115,3110,3106,3101,3096,3091,3087,3082,3077,3072,3068,3063,3058,3053,3048,3042,3037,2453,766],[1545,3251,3247,3242,3238,3233,3229,3224,3219,3215,3210,3205,3201,3196,3191,3187,3182,3177,3173,3168,3163,3158,3154,3149,3144,3139,3135,3130,3125,3120,3116,3111,3106,3101,3097,3092,3087,3082,3078,3073,3068,3063,3058,3053,3048,3042,3037,2453,766],[1593,3299,3295,3290,3286,3281,3277,3272,3268,3263,3258,3254,3249,3244,3240,3235,3230,3226,3221,3216,3212,3207,3202,3197,3193,3188,3183,3178,3174,3169,3164,3159,3155,3150,3145,3140,3136,3131,3126,3121,3117,3112,3107,3102,3098,3093,3088,3083,3078,3073,3068,3063,3058,3052,3047,2463,776],[1656,3362,3358,3353,3349,3344,3340,3335,3331,3326,3321,3317,3312,3307,3303,3298,3293,3289,3284,3279,3275,3270,3265,3260,3256,3251,3246,3241,3237,3232,3227,3222,3218,3213,3208,3203,3199,3194,3189,3184,3180,3175,3170,3165,3161,3156,3151,3146,3142,3137,3132,3127,3123,3118,3113,3108,3103,3098,3093,3088,3083,3077,3072,2488,801]] 3215 3237,.b1 10 8 (-62) (-48) [9,19,29,39,49,69] [59,79] [[124,459,459,340,459,340,459,459,0],[0,715,1430,2146,2146,2481,2901,2862,2901],[679,1394,1343,343,0,1301,3445,4609,4609],[0,2463,2631,2798,1464,2314,3133,3467,3467],[0,0,0,4,4,4,4,4,4],[3643,3643,2569,3387,0,3387,2570,3628,3647]] [[9,464,464,464,464,345,464,466,0],[0,0,455,910,1200,1580,1960,1960,1960],[1215,1670,1442,320,0,1346,3325,4609,4609],[2302,2302,1836,1370,903,0,903,903,437],[0,0,0,32,32,34,34,34,34],[3520,3520,2513,828,0,821,2497,3522,3554]] [[0],[124,459,459,340,459,340,459,459,0],[124,839,1554,2270,2605,2605,3025,3360,3360,3360,3360,3321,3360,3360,3360,3360,2901],[803,1518,2233,2949,3664,3999,3999,4733,5448,6163,6879,7214,7214,7634,7969,7969,7969,7969,7969,7969,7969,7969,7969,7969,7510],[803,3266,3981,4696,5412,6127,6462,6630,7196,7911,8626,9342,9677,9845,10097,10432,10600,10767,10767,10767,11102,11436,11436,11436,11436,11436,11436,11436,11436,11436,11436,11436,10977],[803,3266,3981,4696,5412,6127,6462,6630,7196,7911,8626,9342,9677,9845,10097,10432,10600,10767,10767,10767,11102,11436,11436,11436,11440,11440,11440,11440,11440,11440,11440,11440,11440,11440,11440,11440,11440,11440,11440,11440,10981],[4446,6909,7624,8339,9055,9770,10105,10273,10839,11554,12269,12985,13320,13488,13740,14075,14243,14410,14410,14410,14745,15079,15079,15079,15083,15083,15083,15083,15083,15083,15083,15083,15087,15087,15087,15087,15087,15087,15087,15087,15087,15087,15087,15087,15087,15087,15087,15087,14628]] [[0],[9,464,464,464,464,345,464,466,0],[9,464,464,919,1374,1664,2044,2424,2424,2424,2424,2424,2424,2426,2426,2426,1960],[1224,1679,2134,2134,2589,3044,3334,4618,5073,5073,5528,5983,6273,6653,7033,7033,7033,7033,7033,7033,7035,7035,7035,7035,6569],[3526,3981,4436,4436,4891,5346,5636,6920,7375,7375,7830,8285,8575,8955,9335,9335,9335,9335,9335,9335,9337,9337,9337,9337,9337,8871,8405,7939,7938,7938,7938,7472,7006],[3526,3981,4436,4436,4891,5346,5636,6920,7375,7375,7830,8285,8575,8955,9335,9335,9335,9367,9367,9369,9369,9369,9369,9369,9369,9371,9371,9371,9371,9371,9371,9371,9371,8905,8439,7973,7972,7972,7972,7506,7040],[7046,7501,7956,7956,8411,8866,9156,10440,10895,10895,11350,11805,12095,12475,12855,12855,12855,12887,12887,12889,12889,12889,12889,12889,12889,12921,12921,12923,12923,12923,12923,12923,12923,12925,12925,12925,12925,12925,12925,12925,12925,12459,11993,11527,11526,11526,11526,11060,10594]] 15083 12889,.b1 11 20 (-56) (-56) [10,21,32,43,54,65,76] [] [[125,3839,4031,4031,4031,4031,4031,3811,0],[0,95,95,95,95,95,95,95,95],[103,103,0,103,21,103,100,103,103],[184,184,0,184,104,184,184,184,184],[124,507,507,436,507,436,507,507,0],[80,80,80,0,0,0,80,80,80],[124,364,364,245,284,284,364,364,0]] [[8,3843,4035,4035,4035,4035,4035,3815,0],[0,192,192,192,192,192,192,192,44],[27,27,13,27,0,27,23,27,27],[213,11,213,213,138,213,213,0,213],[9,512,512,441,512,441,512,512,0],[80,80,80,0,0,0,80,80,80],[9,384,384,265,289,265,384,384,0]] [[0],[125,3839,4031,4031,4031,4031,4031,3811,0],[125,3839,4031,4126,4126,4126,4126,4126,4126,4126,4126,4126,4126,4126,4126,3906,95],[228,3942,4134,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4229,4009,198],[412,4126,4318,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4413,4193,382],[536,4250,4633,4825,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4700,4193,382],[616,4330,4713,4905,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,4780,4273,462],[740,4454,4837,5077,5269,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5364,5144,4780,4273,462]] [[0],[8,3843,4035,4035,4035,4035,4035,3815,0],[8,3843,4035,4227,4227,4227,4227,4227,4227,4227,4227,4227,4227,4227,4079,3859,44],[35,3870,4062,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4254,4106,3886,71],[248,4083,4275,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4467,4319,4099,284],[257,4092,4595,4787,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4979,4831,4611,4099,284],[337,4172,4675,4867,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,5059,4911,4691,4179,364],[346,4181,4684,5059,5251,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5443,5295,5075,4691,4179,364]] 5364 5443,.b1 12 8 (-48) (-32) [11,23,35,47] [59,71] [[254,286,66,414,263,348,0,185,165],[249,194,98,66,32,0,32,64,160],[249,194,98,66,32,0,32,64,160],[249,194,98,66,32,0,32,128,160]] [[145,138,24,325,233,318,0,126,94],[1022,704,672,352,256,224,128,32,0],[1022,926,798,576,448,288,128,32,0],[1022,862,702,512,352,224,128,32,0]] [[0],[254,286,66,414,263,348,0,185,165],[503,535,480,663,608,597,542,446,414,446,478,574,423,508,249,345,325],[752,784,729,912,857,846,791,736,663,695,727,823,768,757,702,606,574,606,638,734,583,668,409,505,485],[1001,1033,978,1161,1106,1095,1040,985,930,944,1040,1072,1017,1006,951,896,823,855,951,983,928,917,862,766,734,766,862,894,796,828,633,665,645]] [[0],[145,138,24,325,233,318,0,126,94],[1167,1160,1046,1347,1255,1340,1022,1148,1116,798,766,446,350,318,222,126,94],[2189,2182,2086,2369,2277,2362,2266,2170,2138,2042,1914,1692,1564,1404,1244,1148,1116,1020,892,670,542,382,222,126,94],[3211,3204,3108,3391,3299,3384,3288,3192,3160,3064,2936,2776,2616,2426,2266,2170,2138,2042,1914,1754,1594,1404,1244,1148,1116,1020,892,670,542,382,222,126,94]] 734 2138,.b1 13 24 (-48) (-48) [12,25,38,51,64,77] [] [[124,3726,3854,3849,3849,3849,3854,3698,0],[0,10,10,5,5,5,10,10,5],[341,351,18,346,86,280,0,351,346],[0,0,0,0,0,0,0,0,0],[124,412,412,293,316,293,412,412,0],[192,192,192,96,96,0,96,192,192]] [[9,3732,3860,3854,3854,3854,3860,3703,0],[0,28,28,23,22,23,28,28,2],[280,309,24,309,169,309,0,309,282],[0,0,0,0,0,0,0,0,0],[9,368,368,249,321,249,368,368,0],[142,142,96,96,96,0,96,142,142]] [[0],[124,3726,3854,3849,3849,3849,3854,3698,0],[124,3726,3854,3864,3864,3859,3859,3864,3864,3864,3859,3859,3864,3864,3859,3703,5],[465,4067,4195,4205,4215,4215,4210,4210,4215,4215,4215,4215,4210,4215,4215,4215,4215,4210,4210,4215,4215,4210,4205,4049,351],[465,4067,4195,4205,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4215,4210,4205,4049,351],[589,4191,4479,4607,4617,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4627,4622,4617,4461,4049,351],[781,4383,4671,4799,4809,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4819,4814,4809,4653,4241,543]] [[0],[9,3732,3860,3854,3854,3854,3860,3703,0],[9,3732,3860,3888,3888,3883,3882,3888,3888,3888,3882,3883,3888,3888,3862,3705,2],[289,4012,4140,4169,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4171,4144,3987,284],[289,4012,4140,4169,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4197,4171,4144,3987,284],[298,4021,4380,4508,4537,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4565,4539,4512,4355,3987,284],[440,4163,4522,4650,4679,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4707,4681,4654,4497,4129,426]] 4819 4707,.b1 14 12 (-40) (-40) [13,27,41,55,69] [] [[125,397,396,277,356,277,396,396,0],[122,83,82,43,0,0,41,41,81],[82,83,42,41,0,1,1,41,41],[170,122,130,48,0,40,88,88,128],[2908,2867,2627,0,2435,0,2627,2824,2864]] [[9,424,424,305,361,305,423,424,0],[119,63,115,0,0,14,113,76,115],[9,5,4,0,0,0,3,4,5],[56,52,52,4,0,2,50,51,52],[432,432,192,48,0,48,192,427,428]] [[0],[125,397,396,277,356,277,396,396,0],[247,519,518,479,478,439,518,518,479,478,477,397,437,437,477,477,81],[329,601,602,601,562,561,600,601,601,562,561,560,519,559,559,560,560,519,518,478,478,518,518,518,122],[499,771,772,771,732,731,770,771,771,732,731,730,691,729,729,730,730,690,690,688,648,688,688,688,688,648,646,606,606,646,646,646,250],[3407,3679,3680,3679,3640,3639,3678,3679,3679,3640,3639,3638,3599,3637,3637,3638,3638,3598,3598,3596,3556,3596,3596,3596,3596,3556,3554,3552,3514,3554,3554,3554,3552,3512,3510,3470,3470,3510,3510,3510,3114]] [[0],[9,424,424,305,361,305,423,424,0],[128,543,543,539,539,424,542,543,538,539,539,437,536,537,538,539,115],[137,552,552,548,548,544,551,552,548,548,548,544,545,546,547,548,544,544,544,540,541,542,543,544,120],[193,608,608,604,604,600,607,608,604,604,604,600,601,602,603,604,600,600,600,596,597,598,599,600,596,596,596,592,593,594,595,596,172],[625,1040,1040,1040,1036,1036,1039,1040,1040,1036,1036,1036,1033,1034,1035,1036,1036,1032,1032,1032,1029,1030,1031,1032,1032,1028,1028,1028,1025,1026,1027,1028,1028,1024,1024,1020,1021,1022,1023,1024,600]] 3556 1029,.b1 15 16 (-40) (-40) [14,29,44,74] [59] [[188,124,64,7,64,0,64,0,64],[124,184,120,60,124,60,0,188,124],[188,124,116,52,64,0,64,0,64],[189,125,137,73,9,0,64,0,64]] [[73,0,64,6,69,5,63,0,64],[0,361,288,366,430,357,421,489,425],[74,10,69,5,68,4,64,0,63],[70,6,69,5,64,0,64,0,59]] [[0],[188,124,64,7,64,0,64,0,64],[312,372,308,248,312,248,188,376,312,252,195,252,188,252,188,252,188],[500,560,496,488,500,436,428,564,500,492,428,440,376,440,376,440,376,368,304,316,252,316,252,316,252],[689,749,685,697,689,625,637,753,689,701,637,629,565,629,565,629,565,577,513,505,441,505,441,505,441,453,389,380,316,380,316,380,316]] [[0],[73,0,64,6,69,5,63,0,64],[73,434,361,439,503,430,494,562,499,553,495,558,494,552,489,553,489],[147,508,444,513,577,513,572,636,573,631,569,632,568,627,563,627,563,622,558,621,557,617,553,616,552],[217,578,514,583,647,583,646,706,643,705,642,702,638,701,637,697,633,696,632,691,627,691,627,686,622,685,621,681,617,680,616,675,611]] 441 627,.b1 16 16 (-38) (-24) [15,31,47,63] [79] [[177,118,83,99,143,57,20,59,0],[221,162,98,142,78,123,59,0,44],[271,212,20,59,0,69,109,50,94],[221,162,98,142,78,123,59,0,44]] [[0,26,90,154,272,336,267,426,561],[0,26,90,246,272,336,400,517,581],[0,26,90,154,271,335,361,425,581],[0,26,90,246,272,336,400,517,581]] [[0],[177,118,83,99,143,57,20,59,0],[398,339,304,320,364,305,241,285,222,266,202,143,187,123,64,103,44],[669,610,575,591,635,576,517,556,497,537,478,414,458,399,335,379,316,360,296,237,281,217,158,197,138],[890,831,796,812,856,797,738,777,718,758,699,640,679,620,660,601,541,581,522,458,502,443,483,423,360,404,340,281,325,261,202,241,182]] [[0],[0,26,90,154,272,336,267,426,561],[0,26,90,246,272,336,400,518,582,608,672,807,853,917,961,1078,1142],[0,26,90,246,272,336,400,518,582,608,672,827,853,917,981,1099,1163,1189,1253,1388,1434,1498,1542,1659,1723],[0,26,90,246,272,336,492,518,582,646,764,828,854,918,1073,1099,1163,1227,1345,1409,1435,1499,1634,1680,1744,1788,1905,1969,2015,2079,2176,2240,2304]] 458 854,.b1 17 32 (-32) (-32) [16,33,50,67] [] [[124,4174,4558,4558,4558,4558,4558,4146,0],[0,170,170,170,170,170,170,170,0],[125,1151,868,1151,1097,1151,868,1151,0],[194,194,66,194,194,128,0,128,194]] [[8,4179,4563,4563,4563,4563,4563,4151,0],[6,301,301,301,301,301,301,301,0],[9,1155,1150,1155,1102,1155,1150,1155,0],[277,230,1,277,272,277,0,230,272]] [[0],[124,4174,4558,4558,4558,4558,4558,4146,0],[124,4174,4558,4728,4728,4728,4728,4728,4728,4728,4728,4728,4728,4728,4558,4146,0],[249,4299,5325,5709,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5879,5709,5297,4146,0],[443,4493,5519,5903,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,6073,5903,5491,4340,194]] [[0],[8,4179,4563,4563,4563,4563,4563,4151,0],[14,4185,4569,4864,4864,4864,4864,4864,4864,4864,4864,4864,4864,4864,4563,4151,0],[23,4194,5340,5724,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,6019,5718,5306,4151,0],[300,4471,5617,6001,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6296,6291,6291,6291,5990,5578,4423,272]] 6073 6296,.b1 19 36 (-32) (-32) [18,37,56,75] [] [[124,3727,3849,3843,3849,3843,3849,3698,0],[100,95,100,0,59,0,100,106,100],[125,703,582,703,585,703,582,703,0],[138,144,65,144,138,144,0,66,149]] [[8,3731,3865,3859,3853,3859,3865,3703,0],[48,104,98,0,98,92,98,104,98],[8,707,586,707,589,707,586,707,0],[29,88,22,88,83,81,0,88,83]] [[0],[124,3727,3849,3843,3849,3843,3849,3698,0],[224,3827,3949,3944,3949,3944,3949,3944,3949,3955,3949,3955,3949,3955,3949,3798,100],[349,3952,4530,4652,4647,4652,4647,4652,4647,4652,4658,4652,4658,4652,4658,4652,4658,4652,4658,4652,4658,4652,4501,3798,100],[487,4090,4668,4790,4796,4791,4796,4791,4796,4791,4796,4802,4796,4802,4796,4802,4796,4802,4807,4802,4807,4802,4807,4802,4807,4802,4807,4801,4807,4801,4650,3947,249]] [[0],[8,3731,3865,3859,3853,3859,3865,3703,0],[56,3779,3913,3969,3963,3957,3963,3969,3963,3969,3963,3957,3963,3969,3963,3801,98],[64,3787,4486,4620,4676,4670,4676,4670,4676,4670,4676,4670,4676,4670,4676,4670,4676,4670,4676,4670,4676,4670,4508,3801,98],[93,3816,4515,4649,4708,4764,4758,4764,4759,4764,4759,4764,4759,4764,4759,4764,4759,4764,4759,4764,4759,4764,4759,4764,4759,4764,4759,4764,4759,4753,4591,3884,181]] 4796 4759,.b1 30 16 (-16) (-16) [29] [59] [[4096,3136,2304,1600,1024,576,256,64,0]] [[4096,3136,2304,1600,1024,576,256,64,0]] [[0],[4096,3136,2304,1600,1024,576,256,64,0]] [[0],[4096,3136,2304,1600,1024,576,256,64,0]] 0 0,.b1 36 24 (-16) 0 [35] [71] [[6144,4704,3456,2400,1536,864,384,96,0]] [[0,96,384,864,1536,2400,3456,4704,6144]] [[0],[6144,4704,3456,2400,1536,864,384,96,0]] [[0],[0,96,384,864,1536,2400,3456,4704,6144]] 0 0,.b1 40 32 (-14) 0 [39] [79] [[6272,4608,3200,2048,1152,512,128,0,128]] [[0,128,512,1152,2048,3200,4608,6272,8192]] [[0],[6272,4608,3200,2048,1152,512,128,0,128]] [[0],[0,128,512,1152,2048,3200,4608,6272,8192]] 0 0,.b2 20 16 (-14) 0 2169 19 39 [59,79] [(10,4275),(16,2304),(18,3674),(26,1664),(27,2686),(35,721),(36,2346),(44,377),(45,2285),(53,320),(54,2138),(62,128),(64,1971),(70,0),(74,1664),(75,998),(76,388),(77,320),(78,128)] [(9,4601),(18,3897),(27,3321),(36,2873),(45,2553),(54,2361),(63,2297),(73,2169),(74,1798),(75,1145),(76,774),(77,454),(78,200),(79,159),(80,0)],.b2 24 16 (-8) 8 757 23 47 [71] [(1,953),(2,761),(3,556),(4,722),(5,820),(6,1268),(7,1588),(9,618),(18,298),(26,1268),(27,61),(35,1076),(36,0),(44,1012),(45,61),(53,1076),(54,298),(62,1268),(63,339),(71,1460),(73,692),(74,500),(75,436),(76,500),(77,692),(78,1012),(79,1332)] [(1,1344),(2,1139),(3,899),(4,936),(5,906),(6,1227),(7,1543),(9,576),(18,256),(27,64),(36,0),(45,64),(54,256),(63,576),(72,768),(73,1083),(74,891),(75,779),(76,715),(77,779),(78,971),(79,1291),(80,1739)],.b2 28 24 0 0 1722 27 55 [] [(2,311),(3,279),(4,123),(5,264),(6,289),(10,280),(16,267),(18,280),(26,234),(27,239),(35,237),(36,6),(44,0),(45,215),(53,214),(54,256),(62,210),(64,234),(70,210),(74,201),(75,297),(76,40),(77,275),(78,172)] [(1,1608),(2,1543),(3,1440),(4,1521),(5,1425),(6,1521),(7,1584),(9,1608),(18,1512),(26,1466),(27,1508),(35,1507),(36,5),(44,0),(45,1485),(53,1483),(54,1488),(62,1442),(63,1434),(71,1538),(73,1485),(74,1433),(75,1458),(76,1438),(77,1436),(78,1411),(79,1471)],.b2 29 56 0 0 7363 28 57 [] [(4,129),(13,4627),(20,4889),(21,5267),(22,5209),(23,5267),(24,4889),(29,5267),(33,5267),(37,4627),(38,5209),(42,5209),(44,0),(47,5267),(51,5267),(56,4889),(57,5267),(58,5209),(59,5267),(60,4889),(76,4)] [(4,120),(12,2256),(13,2378),(14,2256),(20,2320),(24,2320),(28,2256),(34,2256),(36,0),(37,2378),(43,2350),(46,2256),(52,2256),(56,2320),(60,2320),(66,2256),(67,2350),(68,2256)],.b2 31 60 0 0 6619 30 61 [] [(4,129),(20,4633),(21,4915),(22,4825),(23,4915),(24,4633),(29,4915),(33,4915),(38,4825),(42,4825),(44,0),(47,4915),(51,4915),(56,4633),(57,4915),(58,4825),(59,4915),(60,4633)] [(4,0),(12,1944),(13,2034),(14,1944),(20,1944),(24,1944),(28,1944),(34,1944),(37,2034),(43,2006),(46,1944),(52,1944),(56,1944),(60,1944),(66,1944),(67,2006),(68,1944)],.b2 32 32 0 0 705 31 63 [] [(2,420),(3,284),(4,322),(5,194),(6,187),(10,525),(16,34),(18,692),(26,61),(27,632),(35,46),(36,705),(44,115),(45,586),(53,0),(54,698),(62,67),(64,598),(70,96),(74,445),(75,438),(76,375),(77,341),(78,205)] [(2,492),(3,357),(4,272),(5,267),(6,260),(10,598),(16,107),(18,638),(26,7),(27,705),(35,119),(36,590),(44,0),(45,659),(53,73),(54,644),(62,13),(64,671),(70,169),(74,518),(75,511),(76,324),(77,413),(78,278)],.b2 33 40 0 0 521 32 65 [] [(3,361),(4,521),(5,361),(10,100),(11,171),(15,161),(16,100),(19,260),(25,260),(27,361),(35,356),(36,455),(44,446),(45,295),(53,290),(55,160),(61,160),(64,11),(65,171),(69,160),(70,0),(75,338),(76,397),(77,331)] [(1,681),(2,350),(3,190),(4,124),(5,183),(6,343),(7,670),(9,681),(18,391),(26,386),(27,231),(35,226),(36,75),(44,66),(45,165),(53,160),(54,325),(62,320),(63,581),(71,581),(73,581),(74,320),(75,160),(76,0),(77,160),(78,320),(79,581)],.b2 34 32 0 0 456 33 67 [] [(4,124),(11,289),(12,170),(14,170),(15,289),(19,289),(25,289),(28,170),(34,170),(36,129),(44,126),(46,170),(52,170),(55,289),(61,289),(65,289),(66,170),(68,170),(69,289),(76,0)] [(3,414),(4,456),(5,414),(10,295),(16,295),(19,0),(25,0),(27,414),(35,414),(36,330),(44,327),(45,414),(53,414),(55,66),(61,66),(64,272),(65,167),(69,167),(70,261),(75,391),(76,332),(77,384)],.b2 35 48 0 0 281 34 69 [] [(3,250),(4,271),(5,250),(10,100),(16,100),(27,250),(35,245),(36,150),(44,141),(45,184),(53,179),(64,11),(70,0),(75,227),(76,146),(77,219)] [(1,472),(2,253),(3,14),(4,95),(5,22),(6,246),(7,462),(9,472),(18,294),(26,213),(27,102),(35,66),(36,139),(44,130),(45,36),(53,0),(54,228),(62,147),(63,303),(71,372),(73,347),(74,141),(75,31),(76,10),(77,31),(78,126),(79,346),(80,564)],.b2 37 72 0 0 5185 36 73 [] [(4,129),(13,3731),(20,3865),(21,3859),(23,3859),(24,3865),(29,3859),(33,3859),(37,3731),(43,3703),(44,0),(47,3859),(51,3859),(56,3865),(57,3859),(59,3859),(60,3865),(67,3703)] [(4,120),(12,1488),(13,1482),(14,1488),(20,1296),(24,1296),(28,1488),(34,1488),(36,0),(37,1482),(43,1454),(46,1488),(52,1488),(56,1296),(60,1296),(66,1488),(67,1454),(68,1488)],.b2 38 36 0 0 353 37 75 [] [(3,124),(4,286),(5,31),(11,338),(15,338),(19,327),(25,327),(27,175),(35,120),(36,257),(44,198),(45,109),(53,54),(55,327),(61,327),(65,327),(69,326),(75,101),(76,162),(77,0)] [(2,171),(3,245),(4,191),(5,252),(6,170),(10,170),(16,170),(18,170),(26,66),(27,299),(35,240),(36,125),(44,62),(45,233),(53,174),(54,170),(62,66),(64,159),(70,148),(74,9),(75,211),(76,56),(77,211),(78,0)],.b2 39 48 0 0 571 38 77 [] [(2,163),(3,355),(4,547),(5,355),(6,163),(10,163),(16,163),(18,163),(26,111),(27,379),(35,372),(36,571),(44,560),(45,379),(53,372),(54,116),(62,63),(64,74),(70,63),(74,7),(75,327),(76,418),(77,320),(78,0)] [(1,700),(2,443),(3,251),(4,153),(5,244),(6,436),(7,689),(9,700),(18,391),(26,384),(27,199),(35,192),(36,11),(44,0),(45,199),(53,192),(54,391),(62,384),(63,600),(71,600),(73,600),(74,408),(75,216),(76,24),(77,216),(78,408),(79,600)],.b3 18 12 (-8) 8 14045 17 35 53 [71] [(2,354),(3,260),(4,125),(5,268),(6,349),(10,287),(16,314),(18,287),(26,273),(27,261),(35,293),(36,0),(44,27),(45,203),(53,234),(54,234),(62,220),(64,199),(70,215),(74,228),(75,262),(76,26),(77,263),(78,215)] [(1,5709),(2,3848),(3,1383),(4,0),(5,144),(6,1440),(7,2009),(9,7183),(18,6780),(27,6292),(36,5662),(45,7274),(54,9865),(63,11697),(72,11774),(73,11726),(74,9878),(75,7541),(76,6057),(77,6295),(78,7463),(79,8036),(80,7800)] [(1,2103),(2,2055),(3,718),(4,224),(5,944),(6,2042),(7,2090),(9,2098),(18,1584),(26,2036),(27,718),(35,838),(36,224),(44,149),(45,718),(53,838),(54,1997),(62,1983),(63,1928),(71,2031),(73,1970),(74,1783),(75,515),(76,0),(77,740),(78,1916),(79,1964)] [[-1,-1,-1,6063,5969,5834,5977,6058,4197,2363,2269,2134,2277,2358,-1,-1,-1],[-1,-1,7537,7443,7308,7451,7532,1727,6023,4162,1697,314,458,1754,2323,-1,-1],[-1,7470,7134,7040,6905,7048,7129,7497,-1,5982,4121,1656,273,417,1713,2282,-1],[7470,7067,6646,6552,6417,6560,6641,7094,7456,6002,4141,1676,293,437,1733,2302,-1],[7444,6579,6016,5922,5787,5930,6011,6606,7476,5736,3875,1410,27,171,1467,2036,-1],[7183,5949,7628,7534,7399,7542,7623,5976,7210,5943,4082,1617,234,378,1674,2243,-1],[7386,7561,10219,10125,9990,10133,10214,7588,7417,5929,4068,1603,220,364,1660,2229,-1],[7561,10152,12051,11957,11822,11965,12046,10179,7547,4063,1598,215,359,1655,2224,-1,-1],[10152,11984,12128,12080,11986,12042,12123,12075,10227,8390,8296,8161,8304,8385,8149,-1,-1],[11984,12061,12013,10165,7828,7446,7398,12088,12040,10192,7855,6371,6609,7777,8350,8114,-1],[12061,12013,10165,7828,6806,7043,7750,8323,12047,11999,10151,7814,6330,6568,7736,8309,8073],[12035,11987,10139,7802,6318,6556,7724,8297,12067,12019,10171,7834,6350,6588,7756,8329,8093],[11900,11726,9878,7541,6057,6295,7463,8036,11931,11753,9905,7568,6084,6322,7490,8063,7827],[11977,11929,10081,7744,7300,7537,7666,10080,12008,11960,10112,7775,6291,6529,7697,8270,8034],[12008,11960,10112,10127,9891,10128,10080,11912,11994,11946,10098,7761,6277,6515,7683,8256,8020],[-1,11973,11925,11959,11723,11960,11912,11989,11941,10093,7756,6272,6510,7678,8251,8015,-1],[-1,-1,12002,12036,11988,12037,11989,11941,10093,8264,8298,8062,8299,8251,8015,-1,-1]],.b3 21 24 0 0 3051 20 41 62 [] [(3,72),(4,268),(5,72),(11,123),(15,123),(19,123),(25,123),(27,72),(35,66),(36,148),(44,139),(45,6),(53,0),(55,123),(61,123),(65,123),(69,122),(75,48),(76,144),(77,41)] [(1,2393),(2,2048),(3,656),(4,85),(5,656),(6,2025),(7,2380),(9,2348),(18,2017),(26,1969),(27,689),(35,686),(36,38),(44,31),(45,663),(53,660),(54,1992),(62,1944),(63,2161),(71,2263),(73,2269),(74,1937),(75,673),(76,0),(77,665),(78,1906),(79,2265)] [(2,739),(3,356),(4,126),(5,366),(6,734),(10,544),(16,529),(18,667),(26,655),(27,357),(35,390),(36,0),(44,29),(45,300),(53,333),(54,615),(62,603),(64,436),(70,410),(74,615),(75,360),(76,28),(77,362),(78,602)] [[-1,-1,-1,-1,2465,2661,2465,2120,728,2097,2452,2648,2452,-1,-1,-1,-1],[-1,-1,-1,2516,2616,2420,208,2516,2171,2503,208,779,2148,2503,-1,-1,-1],[-1,-1,2516,2171,2285,2089,2471,2148,2516,2171,779,2041,2237,2148,2503,-1,-1],[-1,2471,2140,761,957,761,2140,2471,-1,2459,2114,758,954,758,2092,2446,-1],[2420,2541,2196,804,306,804,2173,2528,2414,2532,2187,795,299,795,2164,2519,-1],[2496,2399,2054,735,931,735,2031,2386,2487,2393,2048,732,928,732,2025,2380,2035],[2354,161,2516,2171,2260,2064,786,2148,2516,2171,783,2016,2212,2148,2503,154,2108],[2023,2471,2115,2516,2429,2233,2115,2515,2170,2503,2067,2335,2531,2502,2067,783,1969],[735,2140,2471,-1,2441,2537,2470,2140,745,2092,2428,2533,2421,-1,2386,2092,726],[2064,2284,2140,2396,2492,2389,2139,2392,2060,2388,2092,788,2029,2388,2091,2386,2010],[2233,161,2392,2065,2161,2058,811,2029,2392,2060,809,2017,2113,2029,2388,154,2329],[2309,2341,2009,745,833,737,1978,2337,2411,2335,2003,739,830,731,1972,2331,2402],[2167,2417,2085,821,182,813,2054,2413,2269,2408,2076,812,175,804,2045,2404,2263],[-1,2284,2115,711,807,704,2114,2284,-1,2386,2067,708,804,701,2066,2386,-1],[-1,-1,2392,2060,2136,2033,2283,2029,2392,2060,2386,1992,2088,2029,2388,-1,-1],[-1,-1,-1,2392,2305,2202,123,2391,2059,2388,122,2311,2407,2387,-1,-1,-1],[-1,-1,-1,-1,2317,2413,2310,1978,714,1954,2313,2409,2306,-1,-1,-1,-1]],.b3 22 20 0 0 3486 21 43 65 [] [(4,450),(11,594),(12,379),(14,379),(15,594),(19,594),(25,594),(28,379),(34,379),(36,427),(44,374),(46,379),(52,379),(55,594),(61,594),(65,594),(66,379),(68,379),(69,593),(75,7),(76,231),(77,0)] [(2,385),(3,718),(4,798),(5,718),(6,362),(10,786),(11,1),(15,1),(16,797),(18,503),(26,453),(27,718),(35,713),(36,682),(44,673),(45,652),(53,647),(54,253),(62,203),(64,697),(65,1),(69,0),(70,697),(74,234),(75,695),(76,673),(77,687),(78,203)] [(1,2325),(2,1990),(3,642),(4,73),(5,649),(6,1973),(7,2321),(9,2284),(18,1882),(26,1836),(27,601),(35,600),(36,2),(44,0),(45,601),(53,599),(54,1882),(62,1835),(63,2155),(71,2254),(73,2259),(74,1867),(75,648),(76,71),(77,640),(78,1835),(79,2254)] [[-1,-1,-1,-1,-1,-1,835,1168,-1,1168,812,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,979,1312,1392,1312,1097,1312,1392,1312,956,-1,-1,-1,-1],[-1,-1,-1,1380,1312,1392,1312,1380,595,1391,1312,1392,1312,1391,-1,-1,-1],[-1,-1,1380,882,1168,1177,1097,741,1391,764,1097,1177,1163,832,1391,-1,-1],[-1,1097,1312,1145,1225,1145,1312,1097,1176,1047,1307,1092,1172,1092,1307,1047,-1],[-1,1312,1276,1061,1102,1177,1276,1312,-1,1307,1267,1177,1097,1052,1267,1307,-1],[930,1276,1246,1031,1312,1392,1312,1276,1176,1267,1312,1392,1312,1026,1241,1267,827],[1145,1246,1380,632,979,1312,1392,1312,1391,1311,1391,1311,955,595,1391,1241,1087],[-1,1097,-1,1380,1165,392,1165,1379,1123,1391,1176,380,1176,1390,-1,1092,-1],[1079,1312,1291,882,828,1289,1267,1312,1291,1307,1267,1281,797,832,1291,1307,1021],[680,1276,1312,1097,1289,1267,1311,1276,1076,1267,1307,1267,1281,1092,1306,1267,577],[-1,1246,1276,1061,1074,1061,1275,1246,-1,1241,1267,1052,1066,1052,1266,1241,-1],[-1,847,1246,1122,1100,1114,1245,847,1076,797,1241,1069,1047,1061,1240,797,-1],[-1,-1,1291,659,1074,1052,1066,594,1291,613,1074,1052,1066,647,1291,-1,-1],[-1,-1,-1,1291,1289,1267,1281,1290,594,1291,1289,1267,1281,1290,-1,-1,-1],[-1,-1,-1,-1,828,1289,1267,1281,1074,1288,1266,1280,796,-1,-1,-1,-1],[-1,-1,-1,-1,-1,241,465,926,695,918,434,203,-1,-1,-1,-1,-1]],.b3 23 44 0 0 7147 22 45 68 [] [(4,129),(13,4067),(20,4249),(21,4387),(22,4249),(23,4387),(24,4249),(29,4387),(33,4387),(36,8),(37,4067),(38,4249),(42,4249),(43,4039),(44,0),(47,4387),(51,4387),(56,4249),(57,4387),(58,4249),(59,4387),(60,4249),(67,4039),(76,4)] [(4,129),(12,1785),(13,1828),(14,1785),(20,1689),(24,1689),(28,1785),(34,1785),(36,9),(37,1828),(43,1799),(44,0),(46,1785),(52,1785),(56,1689),(60,1689),(66,1785),(67,1799),(68,1785),(76,5)] [(4,129),(12,1113),(13,1043),(14,1113),(15,848),(24,793),(28,1113),(34,1113),(36,9),(37,1043),(43,1015),(44,0),(46,1113),(52,1113),(55,848),(56,793),(60,793),(61,848),(66,1113),(67,1015),(68,1113),(69,847),(76,5)] [[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1914,4196,1914,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,4378,5852,4378,5852,4378,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,6034,6172,6215,6172,6215,6172,6034,-1,-1,-1,-1,-1],[-1,-1,-1,-1,138,6172,6215,6172,5938,6172,6215,6172,129,-1,-1,-1,-1],[-1,-1,-1,6034,6172,6034,6172,6034,6076,6034,6172,6034,6172,6034,-1,-1,-1],[-1,-1,4258,6172,6215,6172,6215,6172,5938,6172,6215,6172,6186,6172,4249,-1,-1],[-1,1793,5852,6215,6172,6034,6172,6215,6172,6215,6172,6034,6172,6186,5824,1785,-1],[-1,4076,4258,6172,5938,6076,5938,6172,5938,6172,5938,6076,5938,6172,4249,4039,-1],[-1,1793,5852,6215,6172,6034,6172,6215,6172,6186,6172,6034,6172,6186,5824,1785,-1],[-1,-1,4258,6172,6215,6172,6215,6172,5938,6172,6186,6172,6186,6172,4249,-1,-1],[-1,-1,-1,6034,6172,6034,6172,6034,6076,6034,6172,6034,6172,6034,-1,-1,-1],[-1,-1,-1,-1,13,6172,6186,6172,5938,6172,6186,6172,5,-1,-1,-1,-1],[-1,-1,-1,-1,-1,6034,6172,6186,6172,6186,6172,6034,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,4254,5824,4254,5824,4254,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,1789,4044,1789,-1,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]],.b3 25 40 0 0 1897 24 49 74 [] [(4,129),(11,752),(12,921),(13,819),(14,921),(15,752),(19,752),(20,537),(24,537),(25,752),(28,921),(34,921),(36,9),(37,819),(43,791),(44,0),(46,921),(52,921),(55,752),(56,537),(60,537),(61,752),(65,752),(66,921),(67,791),(68,921),(69,751),(76,5)] [(2,343),(3,259),(4,136),(5,257),(6,284),(10,285),(16,251),(18,276),(26,191),(27,287),(35,247),(36,43),(44,0),(45,221),(53,189),(54,206),(62,122),(64,192),(70,147),(74,187),(75,232),(76,7),(77,222),(78,122)] [(2,874),(3,359),(4,0),(5,364),(6,855),(10,592),(16,598),(18,859),(26,819),(27,410),(35,415),(36,54),(44,56),(45,416),(53,422),(54,865),(62,826),(64,627),(70,622),(74,847),(75,460),(76,0),(77,458),(78,821)] [[-1,-1,-1,-1,-1,-1,472,388,-1,386,413,-1,-1,-1,-1,-1,-1],[-1,-1,-1,-1,1095,1264,1180,1264,1180,1205,1178,1205,1036,-1,-1,-1,-1],[-1,-1,-1,1095,1206,1104,1206,1037,880,1095,1172,1070,1172,1036,-1,-1,-1],[-1,-1,1037,1264,1180,1197,1178,1205,1037,1264,1180,1112,1178,1205,1003,-1,-1],[-1,1028,1206,1208,1106,1208,1076,1103,1206,1134,1050,1168,1066,1168,1172,943,-1],[-1,1197,1104,1264,1180,1057,1178,1205,1076,1264,1180,1057,1178,1205,1042,1112,-1],[285,1208,1206,1142,1040,1142,1009,1208,1206,1168,1011,1110,1009,1110,1172,1168,191],[296,1197,1037,1127,1095,1264,1180,1264,1180,1205,1178,1205,1035,1043,1003,1112,247],[-1,1208,813,1037,1206,1076,1206,1208,141,1168,1172,1042,1172,1002,728,1168,-1],[230,1127,1028,1197,1067,1197,1153,1127,1153,1043,1143,1112,982,1112,942,1043,189],[215,1142,1113,1208,1078,1208,1038,1142,1113,1110,999,1168,1038,1168,1068,1110,122],[-1,1127,1011,1108,1153,964,1143,1127,983,1108,1153,928,1143,1043,938,1043,-1],[-1,958,1113,1142,1051,1142,1041,958,1113,978,1023,1110,1013,1110,1068,874,-1],[-1,-1,958,1127,1153,1127,1143,1043,944,1108,1153,1043,1143,1043,899,-1,-1],[-1,-1,-1,944,1113,983,1113,943,724,939,1068,938,1068,898,-1,-1,-1],[-1,-1,-1,-1,939,1108,1153,1108,1153,1043,1143,1043,873,-1,-1,-1,-1],[-1,-1,-1,-1,-1,-1,192,237,-1,227,127,-1,-1,-1,-1,-1,-1]],.b3 26 24 0 0 4005 25 51 77 [] [(3,110),(4,372),(5,110),(11,402),(12,0),(14,0),(15,402),(19,402),(25,402),(27,128),(28,0),(34,0),(35,121),(36,269),(44,257),(45,62),(46,0),(52,0),(53,55),(55,402),(61,402),(65,402),(66,0),(68,0),(69,400),(75,82),(76,242),(77,75)] [(2,182),(3,323),(4,263),(5,323),(6,158),(10,253),(16,253),(18,115),(26,65),(27,323),(35,317),(36,143),(44,154),(45,257),(53,251),(54,50),(62,0),(64,164),(70,153),(74,31),(75,300),(76,139),(77,292),(78,0)] [(1,3448),(2,2445),(3,665),(4,0),(5,768),(6,2428),(7,3444),(9,3407),(18,2383),(26,2339),(27,766),(35,767),(36,70),(44,71),(45,796),(53,796),(54,2412),(62,2368),(63,3278),(71,3376),(73,3382),(74,2327),(75,675),(76,3),(77,764),(78,2295),(79,3376)] [[-1,-1,-1,-1,-1,292,554,695,433,695,530,268,-1,-1,-1,-1,-1],[-1,-1,-1,-1,584,725,665,725,584,725,665,725,560,-1,-1,-1,-1],[-1,-1,-1,655,725,665,725,655,-1,655,725,665,725,655,-1,-1,-1],[-1,-1,655,451,695,451,517,158,655,182,467,444,689,444,655,-1,-1],[-1,517,725,592,532,592,725,517,253,467,719,580,526,580,719,467,-1],[243,725,545,385,629,385,545,725,236,719,556,378,623,378,556,719,186],[384,545,659,584,725,665,725,560,445,584,725,665,725,560,653,556,322],[592,659,655,50,584,725,665,725,655,723,663,723,558,0,655,653,574],[385,517,-1,655,253,264,424,672,511,664,402,233,253,653,-1,467,372],[526,725,566,115,433,702,541,725,566,719,541,694,402,65,555,719,508],[319,545,725,433,702,541,723,545,313,556,719,541,694,402,717,556,257],[112,659,545,428,565,420,543,659,105,653,556,421,559,413,554,653,55],[-1,452,659,569,408,561,657,452,164,402,653,557,396,549,651,402,-1],[-1,-1,566,362,499,354,450,0,566,31,402,355,493,347,555,-1,-1],[-1,-1,-1,566,702,541,694,564,-1,555,702,541,694,553,-1,-1,-1],[-1,-1,-1,-1,433,702,541,694,431,700,539,692,400,-1,-1,-1,-1],[-1,-1,-1,-1,-1,113,273,542,375,534,242,75,-1,-1,-1,-1,-1]],.b3 27 36 0 0 837 26 53 80 [] [(3,99),(4,253),(5,109),(11,180),(15,34),(19,151),(25,43),(27,100),(35,133),(36,127),(44,156),(45,44),(53,76),(55,108),(61,0),(65,192),(69,45),(75,103),(76,155),(77,105)] [(1,564),(2,271),(3,216),(4,144),(5,0),(6,278),(7,591),(9,535),(18,675),(26,209),(27,218),(35,129),(36,18),(44,120),(45,161),(53,72),(54,301),(62,301),(63,494),(71,527),(73,559),(74,417),(75,422),(76,269),(77,199),(78,271),(79,588)] [(3,112),(4,266),(5,122),(11,68),(15,34),(19,15),(25,0),(27,114),(35,146),(36,140),(44,169),(45,57),(53,89),(55,28),(61,13),(65,53),(69,18),(75,116),(76,169),(77,118)] [[-1,-1,-1,-1,663,817,673,469,325,377,690,844,700,-1,-1,-1,-1],[-1,-1,-1,744,788,644,324,598,458,771,178,34,312,625,-1,-1,-1],[-1,-1,715,774,928,784,569,429,742,314,259,308,462,321,634,-1,-1],[-1,686,855,317,471,327,709,691,-1,697,404,349,382,238,411,724,-1],[635,826,398,343,271,127,405,718,668,720,427,372,373,229,434,747,-1],[775,608,315,260,414,270,322,635,808,640,347,292,325,181,354,667,342],[802,169,672,400,554,410,195,386,831,271,252,400,554,410,591,163,365],[719,643,481,756,747,603,336,609,751,783,481,626,780,636,335,115,285],[262,783,727,-1,667,812,670,675,531,452,707,841,697,-1,561,344,205],[401,645,867,739,690,640,720,593,451,768,401,233,305,622,254,570,434],[594,126,710,778,830,780,350,422,739,460,465,312,364,314,631,120,660],[621,659,517,522,373,323,371,688,654,692,550,555,402,332,404,721,683],[538,686,544,549,396,326,398,715,571,715,573,578,425,355,427,744,603],[-1,603,493,466,316,266,346,632,-1,635,493,498,345,275,347,664,-1],[-1,-1,686,525,530,406,539,379,696,417,719,404,456,406,588,-1,-1],[-1,-1,-1,751,649,614,461,604,463,780,314,630,682,633,-1,-1,-1],[-1,-1,-1,-1,662,714,664,577,527,374,691,743,693,-1,-1,-1,-1]]]
set_option maxRecDepth 200000 in
private def h1_17_menus2 : List (List Nat) := [[],[],[],[],[],[0],[1],[2],[3],[4],[5],[0,6],[7],[1,8],[9],[2,10],[11],[0,3,28],[12],[4,16],[1,29],[5,30],[31],[0,2,6,17],[32],[7,33],[3,34],[1,8,18],[19],[0,4,9,13],[20],[2,10,21],[5,22],[11,23],[1,24],[0,3,6,14,28],[25],[12,26],[7,27],[2,4,15,16],[],[0,1,8,29],[],[5,30],[3,9],[31],[],[0,2,6,10,17],[1],[4,32],[11],[7,33],[],[0,3,28,34],[5],[1,2,8,18],[12],[19],[],[],[],[20],[1,3,29],[2,10,21],[7],[0,5,22,30],[],[11,23],[31],[1,4,8,24],[],[],[],[25],[9,32],[12,26],[1,5],[0,7,27,33],[],[],[3,34]]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s1 : checkS1 h1_17_pins 4096 344696 h1_17_rows1 h1_17_cols1 h1_17_forbMs h1_17_domMs h1_17_bands1 h1_17_menus1 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_gap1 : (decide (sumI h1_17_rows1 + sumI h1_17_cols1 + sumElem (fun b => b.mX + b.mY) h1_17_bands1 - 4096 * (4 * (298856 + 1)) ≤ 344696)) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_dm : checkDomMasks h1_17_domL h1_17_domMs = true := by rfl
private theorem h1_17_ok_domL : h1_17_domL.length = 81 := rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s2_nb : checkS2NoBands h1_17_pins 2 h1_17_rows2 h1_17_cols2 h1_17_domL h1_17_bands2 h1_17_menus2 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s2_b0 : (h1_17_bands2.take 16).all (fun b => b.verify h1_17_pins h1_17_domL 2) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s2_b1 : ((h1_17_bands2.drop 16).take 12).all (fun b => b.verify h1_17_pins h1_17_domL 2) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s2_b2 : (((h1_17_bands2.drop 16).drop 12).take 2).all (fun b => b.verify h1_17_pins h1_17_domL 2) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s2_b3 : ((((h1_17_bands2.drop 16).drop 12).drop 2).take 2).all (fun b => b.verify h1_17_pins h1_17_domL 2) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s2_b4 : (((((h1_17_bands2.drop 16).drop 12).drop 2).drop 2).take 2).all (fun b => b.verify h1_17_pins h1_17_domL 2) = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_s2_b5 : (((((h1_17_bands2.drop 16).drop 12).drop 2).drop 2).drop 2).all (fun b => b.verify h1_17_pins h1_17_domL 2) = true := by rfl
private theorem h1_17_ok_s2 : checkS2 h1_17_pins 2 h1_17_rows2 h1_17_cols2 h1_17_domL h1_17_bands2 h1_17_menus2 = true :=
  checkS2_of_parts h1_17_ok_s2_nb (list_all_of_take_drop 16 _ h1_17_ok_s2_b0 (list_all_of_take_drop 12 _ h1_17_ok_s2_b1 (list_all_of_take_drop 2 _ h1_17_ok_s2_b2 (list_all_of_take_drop 2 _ h1_17_ok_s2_b3 (list_all_of_take_drop 2 _ h1_17_ok_s2_b4 h1_17_ok_s2_b5)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem h1_17_ok_tot2 : (decide (sumI h1_17_rows2 + sumI h1_17_cols2 + sumElem BandAny.margin h1_17_bands2 < 2 * (4 * (298856 + 1)))) = true := by rfl
private theorem h1_17_kill (q : Bij81) (ob : ObeysPins h1_17_pins q.f) (hforb : ∀ i, i < 81 → (nthD h1_17_forbMs i 0).testBit (q.f i) = false) : scoreLHS q.f < 4 * (298856 + 1) :=
  kill_by_S1S2 h1_17_ok_s1 (of_decide_eq_true h1_17_ok_gap1) h1_17_ok_dm h1_17_ok_domL h1_17_ok_s2 (of_decide_eq_true h1_17_ok_tot2) (by decide) (by decide) q ob hforb


private theorem forb_zero (q : Bij81) (forbMs : List Nat) (h : forbMs = List.replicate 81 0) :
    ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false := by
  subst h; intro i _
  have h0 : ∀ (n k : Nat), nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

private theorem forb_one_label (q : Bij81) (forbMs : List Nat) (k : Nat)
    (hother : (List.range 81).all (fun i => decide (i = k) || (nthD forbMs i 0 == 0)) = true)
    (hk : (nthD forbMs k 0).testBit (q.f k) = false) :
    ∀ i, i < 81 → (nthD forbMs i 0).testBit (q.f i) = false := by
  intro i hi
  by_cases hik : i = k
  · subst hik; exact hk
  · have hmem : i ∈ List.range 81 := List.mem_range.mpr hi
    have hall := all_mem (p := fun j => decide (j = k) || (nthD forbMs j 0 == 0)) hother hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
    rcases hall with rfl | h0
    · exact absurd rfl hik
    · rw [h0, Nat.zero_testBit]

private theorem mask_not_in_1 {m s a : Nat} (hs : s < 81) (h1 : s ≠ a)
    (hc : (List.range 81).all (fun x => decide (x = a) || !m.testBit x) = true) :
    m.testBit s = false := by
  have hall := all_mem (p := fun x => decide (x = a) || !m.testBit x) hc (List.mem_range.mpr hs)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hall
  rcases hall with rfl | h0
  · exact absurd rfl h1
  · exact h0

private theorem mask_not_in_2 {m s a b : Nat} (hs : s < 81) (h1 : s ≠ a) (h2 : s ≠ b)
    (hc : (List.range 81).all (fun x => decide (x = a) || decide (x = b) || !m.testBit x) = true) :
    m.testBit s = false := by
  have hall := all_mem (p := fun x => decide (x = a) || decide (x = b) || !m.testBit x) hc (List.mem_range.mpr hs)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hall
  rcases hall with (rfl | rfl) | h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact h0

private theorem mask_not_in_3 {m s a b c : Nat} (hs : s < 81) (h1 : s ≠ a) (h2 : s ≠ b) (h3 : s ≠ c)
    (hc : (List.range 81).all (fun x => decide (x = a) || decide (x = b) || decide (x = c) || !m.testBit x) = true) :
    m.testBit s = false := by
  have hall := all_mem (p := fun x => decide (x = a) || decide (x = b) || decide (x = c) || !m.testBit x) hc (List.mem_range.mpr hs)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hall
  rcases hall with ((rfl | rfl) | rfl) | h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact h0

private theorem obeys_3 (q : Bij81) {i1 i2 i3 s1 s2 s3 : Nat}
    (h1 : q.f i1 = s1) (h2 : q.f i2 = s2) (h3 : q.f i3 = s3) :
    ObeysPins [(i1,s1),(i2,s2),(i3,s3)] q.f := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

private theorem obeys_4 (q : Bij81) {i1 i2 i3 i4 s1 s2 s3 s4 : Nat}
    (h1 : q.f i1 = s1) (h2 : q.f i2 = s2) (h3 : q.f i3 = s3) (h4 : q.f i4 = s4) :
    ObeysPins [(i1,s1),(i2,s2),(i3,s3),(i4,s4)] q.f := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

private theorem obeys_5 (q : Bij81) {i1 i2 i3 i4 i5 s1 s2 s3 s4 s5 : Nat}
    (h1 : q.f i1 = s1) (h2 : q.f i2 = s2) (h3 : q.f i3 = s3) (h4 : q.f i4 = s4) (h5 : q.f i5 = s5) :
    ObeysPins [(i1,s1),(i2,s2),(i3,s3),(i4,s4),(i5,s5)] q.f := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem obeys_7 (q : Bij81) {i1 i2 i3 i4 i5 i6 i7 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (h1 : q.f i1 = s1) (h2 : q.f i2 = s2) (h3 : q.f i3 = s3) (h4 : q.f i4 = s4)
    (h5 : q.f i5 = s5) (h6 : q.f i6 = s6) (h7 : q.f i7 = s7) :
    ObeysPins [(i1,s1),(i2,s2),(i3,s3),(i4,s4),(i5,s5),(i6,s6),(i7,s7)] q.f := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


theorem solve_core (q : Fin (9*9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) :
    (q 79 = (0,7) → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1) ≤ 298845) ∧
    (q 79 = (1,8) → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1) ≤ 298856) := by
  have hscore := four_val_eq_scoreLHS q
  have hb59 : (toBij81 q).f 59 = 0 := by simpa [h59] using toBij81_apply q 59
  have hb71 : (toBij81 q).f 71 = 8 := by simpa [h71] using toBij81_apply q 71
  constructor
  · intro h79
    have hb79 : (toBij81 q).f 79 = 7 := by simpa [h79] using toBij81_apply q 79
    have hlt : scoreLHS (toBij81 q).f < 4 * (298845 + 1) := by
      by_cases h35 : (toBij81 q).f 35 = 72
      · by_cases h47a : (toBij81 q).f 47 = 79
        · exact h1_7_p48_79_kill (toBij81 q) (obeys_5 (toBij81 q) h35 h47a hb59 hb71 hb79) (forb_zero _ _ rfl)
        · by_cases h47b : (toBij81 q).f 47 = 80
          · exact h1_7_p48_80_kill (toBij81 q) (obeys_5 (toBij81 q) h35 h47b hb59 hb71 hb79) (forb_zero _ _ rfl)
          · exact h1_7_c48_kill (toBij81 q) (obeys_4 (toBij81 q) h35 hb59 hb71 hb79)
              (forb_one_label (toBij81 q) h1_7_c48_forbMs 47 (by rfl)
                (mask_not_in_2 ((toBij81 q).flt 47 (by omega)) h47a h47b (by rfl)))
      · exact h1_7_c36_kill (toBij81 q) (obeys_3 (toBij81 q) hb59 hb71 hb79)
          (forb_one_label (toBij81 q) h1_7_c36_forbMs 35 (by rfl)
            (mask_not_in_1 ((toBij81 q).flt 35 (by omega)) h35 (by rfl)))
    omega
  · intro h79
    have hb79 : (toBij81 q).f 79 = 17 := by simpa [h79] using toBij81_apply q 79
    have hlt : scoreLHS (toBij81 q).f < 4 * (298856 + 1) :=
      h1_17_kill (toBij81 q) (obeys_3 (toBij81 q) hb59 hb71 hb79) (forb_zero _ _ rfl)
    omega

end H3R1H1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1.H1 :=
  fun q h59 h71 => H3R1H1.solve_core q h59 h71
