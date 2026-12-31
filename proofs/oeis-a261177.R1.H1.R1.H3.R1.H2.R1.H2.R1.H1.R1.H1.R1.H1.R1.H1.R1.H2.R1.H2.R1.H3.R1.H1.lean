import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! Exact 7-certificate Stage-1 + Stage-2 Delacorte bound for n = 7 leaf
`oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1`.
Credit @Magicalliuning, AI-assisted. Zero `sorry`, zero `native_decide`, standard axioms only. -/

/-!
# Zero-Mathlib Lean 4.33.1 Certificate Checker for Delacorte Squares (n = 7)

Pure `Init` (zero Mathlib import, ~500 MB RSS, ~0.2s startup, ~700k Int checks/s via `rfl`).
Uses direct `List` head/tail recursion (no `Array.getElem?`, no `Finset`, no packed `Nat`
inner-loop bit-shifts).

Supports:
- Unified Stage-1 / pure-S1 / confinement checker (`checkS1` / `checkS1_sound`):
  1D separable prefix-potential bands, optional per-label forbid bitmasks,
  optional reduced-cost `dom` bitmask pruning.
- Unified Stage-2 checker (`checkS2` / `checkS2_sound`):
  `Band0` (all pinned), `Band1` (1D prefix-potential), `Band2` (exact 2D pair table),
  `Band3` (exact 2D prefix-sum DP table) over Stage-1 surviving domains `domL`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace Delacorte7

/-! ## Basic Pure-Init List & Sum Helpers -/

def nthD {α : Type} (xs : List α) (i : Nat) (dflt : α) : α :=
  match xs, i with
  | [], _ => dflt
  | a :: _, 0 => a
  | _ :: as, k + 1 => nthD as k dflt

def sumFN (f : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => f x + sumFN f xs

def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs

def sumElem {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumElem f xs

theorem sumFN_cons (f : Nat → Int) (x : Nat) (xs : List Nat) :
    sumFN f (x :: xs) = f x + sumFN f xs := rfl

theorem sumFN_append (f : Nat → Int) (xs ys : List Nat) :
    sumFN f (xs ++ ys) = sumFN f xs + sumFN f ys := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega

theorem sumFN_add (f g : Nat → Int) (xs : List Nat) :
    sumFN (fun x => f x + g x) xs = sumFN f xs + sumFN g xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega

theorem sumFN_sub (f g : Nat → Int) (xs : List Nat) :
    sumFN (fun x => f x - g x) xs = sumFN f xs - sumFN g xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega

theorem sumFN_mul_left (c : Int) (f : Nat → Int) (xs : List Nat) :
    sumFN (fun x => c * f x) xs = c * sumFN f xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih, Int.mul_add]

theorem sumFN_zero (xs : List Nat) : sumFN (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ as ih => simp [sumFN, ih]

theorem sumFN_congr {f g : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → f x = g x) : sumFN f xs = sumFN g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumFN]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumFN_le_sumFN {f g : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumFN f xs ≤ sumFN g xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumFN]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem sumFN_nonneg {f : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → 0 ≤ f x) : 0 ≤ sumFN f xs := by
  simpa [sumFN_zero] using sumFN_le_sumFN h

theorem sumFN_single_le {f : Nat → Int} {xs : List Nat} {x : Nat}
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

theorem sumFN_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    sumFN (fun x => sumFN (fun y => f x y) ys) xs =
    sumFN (fun y => sumFN (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [sumFN, sumFN_zero]
  | cons a as ih =>
    simp only [sumFN, ih]
    rw [← sumFN_add]

theorem sumElem_add {α : Type} (f g : α → Int) (xs : List α) :
    sumElem (fun x => f x + g x) xs = sumElem f xs + sumElem g xs := by
  induction xs with
  | nil => simp [sumElem]
  | cons a as ih => simp [sumElem, ih]; omega

theorem sumElem_nonneg {α : Type} {f : α → Int} {xs : List α}
    (h : ∀ x, x ∈ xs → 0 ≤ f x) : 0 ≤ sumElem f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumElem]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem sumElem_le_sumElem {α : Type} {f g : α → Int} {xs : List α}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumElem f xs ≤ sumElem g xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumElem]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem sumElem_congr {α : Type} {f g : α → Int} {xs : List α}
    (h : ∀ x, x ∈ xs → f x = g x) : sumElem f xs = sumElem g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumElem]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumI_eq_sumFN (xs : List Int) :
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

theorem all_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.all p = true) (hx : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hx with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

theorem mem_nthD {α : Type} (xs : List α) (i : Nat) (dflt : α) (hi : i < xs.length) :
    nthD xs i dflt ∈ xs := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => exact List.Mem.head _
    | succ k => exact List.Mem.tail _ (ih k (Nat.lt_of_succ_lt_succ hi))

def isNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isNodupB xs

theorem contains_eq_true_iff (xs : List Nat) (x : Nat) :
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

theorem isNodupB_sound {xs : List Nat} (h : isNodupB xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    simp only [isNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have := (contains_eq_true_iff as a).mpr hmem
    rw [h.1] at this; cases this

theorem sumFN_sublist_le {f : Nat → Int} {xs ys : List Nat}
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

theorem sumFN_eq_of_nodup_same {f : Nat → Int} {xs ys : List Nat}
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

theorem remove_mem {ws : List Nat} {u : Nat} (hw : u ∈ ws) :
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

theorem length_le_of_nodup_sub {us vs : List Nat}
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

theorem sumFN_nodup_subset_eq {f : Nat → Int} {xs ys : List Nat}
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

theorem nodup_map_on {xs : List Nat} {q : Nat → Nat}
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

theorem sumFN_bij {q qinv : Nat → Nat} {f : Nat → Int} {m : Nat}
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

/-! ## Core Board Constants & Score Identity (n = 7) -/

def coord (x : Nat) : Int := 2 * (x : Int) - 6

def radCell (s : Nat) : Int :=
  let rx := coord (s / 7)
  let cy := coord (s % 7)
  rx * rx + cy * cy

def groupList (d : Nat) : List Nat :=
  (List.range 49).filter (fun i => (i + 1) % d == 0)

def phi7 : List Int :=
  [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8]

def W7 : List Int :=
  [49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91]

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have : 0 ≤ (-z) * (-z) := Int.mul_nonneg (by omega) (by omega)
    simpa [Int.neg_mul_neg] using this

def penalty7 (q : Nat → Nat) (d : Nat) : Int :=
  if 1 < 49 / d then
    let sx := sumFN (fun i => coord (q i / 7)) (groupList d)
    let sy := sumFN (fun i => coord (q i % 7)) (groupList d)
    nthD phi7 d 0 * (sx * sx + sy * sy)
  else 0

theorem penalty7_nonneg (q : Nat → Nat) (d : Nat) : 0 ≤ penalty7 q d := by
  unfold penalty7
  split
  · have hphi : 0 ≤ nthD phi7 d 0 := by
      have hall : phi7.all (fun x => decide (0 ≤ x)) = true := by rfl
      by_cases hd : d < phi7.length
      · exact of_decide_eq_true (all_mem (p := fun x => decide (0 ≤ x)) hall (mem_nthD phi7 d 0 hd))
      · have : ∀ (xs : List Int) (i : Nat), xs.length ≤ i → nthD xs i 0 = 0 := by
          intro xs i hi; induction xs generalizing i with
          | nil => cases i <;> rfl
          | cons _ _ ih => cases i with | zero => simp only [List.length_cons] at hi; omega | succ m => exact ih m (by simp at hi; omega)
        simp only [this phi7 d (by omega), Int.le_refl]
    exact Int.mul_nonneg hphi (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
  · exact Int.le_refl 0

def scoreLHS (q : Nat → Nat) : Int :=
  sumFN (fun i => nthD W7 i 0 * radCell (q i)) (List.range 49) -
  sumFN (penalty7 q) (List.range 25)

structure Bij49 where
  f : Nat → Nat
  inv : Nat → Nat
  flt : ∀ i, i < 49 → f i < 49
  invlt : ∀ s, s < 49 → inv s < 49
  li : ∀ i, i < 49 → inv (f i) = i
  ri : ∀ s, s < 49 → f (inv s) = s

def ObeysPins (pins : List (Nat × Nat)) (q : Nat → Nat) : Prop :=
  ∀ p, p ∈ pins → q p.1 = p.2

def ObeysForbids (forbs : List (Nat × Nat)) (q : Nat → Nat) : Prop :=
  ∀ p, p ∈ forbs → q p.1 ≠ p.2

/-! ## Bitmask Completeness (`O(|dom|)`) -/

def maskOfAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => maskOfAux (acc ||| (1 <<< x)) xs

def maskOf (L : List Nat) : Nat := maskOfAux 0 L

theorem testBit_maskOfAux {acc : Nat} {L : List Nat} {k : Nat}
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

theorem mem_of_maskOf {L : List Nat} {m k : Nat} (heq : maskOf L = m) (h : m.testBit k = true) :
    k ∈ L := by
  rw [← heq] at h
  rcases testBit_maskOfAux h with h0 | hm
  · simp at h0
  · exact hm

/-! ## Fast List-Head 1D Prefix-Potential Checking -/

def checkShift : List Int → Int → List Int → Bool
  | [], _, _ => true
  | p :: ps, r, q :: qs => decide (p + r ≤ q) && checkShift ps r qs
  | _ :: _, _, [] => false

theorem checkShift_sound {ps qs : List Int} {r : Int}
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

def checkRowShift (p row q : List Int) : Bool :=
  match row with
  | [] => true
  | r :: rs =>
    match q with
    | [] => checkShift p r []
    | _ :: q' => checkShift p r q && checkRowShift p rs q'

theorem checkRowShift_sound {p row q : List Int}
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

def allNonnegRow : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonnegRow xs

theorem allNonnegRow_sound {xs : List Int} (h : allNonnegRow xs = true) :
    ∀ y, 0 ≤ nthD xs y 0 := by
  induction xs with
  | nil => intro y; cases y <;> simp [nthD]
  | cons a as ih =>
    simp only [allNonnegRow, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y
    cases y with
    | zero => exact h.1
    | succ k => exact ih h.2 k

def checkLastAux (margin rate bias : Int) : Nat → List Int → Bool
  | _, [] => true
  | z, v :: vs =>
    let t := bias + 2 * (z : Int)
    decide (v ≤ margin + rate * (t * t)) && checkLastAux margin rate bias (z + 1) vs

theorem checkLastAux_sound {margin rate bias : Int} {start : Nat} {vs : List Int}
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

def checkAxisAux (margin rate bias : Int) (curLen : Nat) :
    List (List Int) → List (List Int) → Bool
  | [], [last] => (last.length == curLen) && checkLastAux margin rate bias 0 last
  | r :: rs, p :: q :: qs =>
    (r.length == 7) && (p.length == curLen) && (q.length == curLen + 6) &&
    allNonnegRow r && checkRowShift p r q &&
    checkAxisAux margin rate bias (curLen + 6) rs (q :: qs)
  | _, _ => false

def checkAxis (margin rate bias : Int) (rows pots : List (List Int)) : Bool :=
  match pots with
  | [p0] :: _ => decide (0 ≤ p0) && checkAxisAux margin rate bias 1 rows pots
  | _ => false

def sumAxisRows (rows : List (List Int)) (cs : List Nat) : Int :=
  match rows, cs with
  | r :: rs, c :: cs' => nthD r c 0 + sumAxisRows rs cs'
  | _, _ => 0

def sumListNat : List Nat → Nat
  | [] => 0
  | c :: cs' => c + sumListNat cs'

theorem checkAxisAux_sound (margin rate bias : Int) (curLen : Nat)
    (rows pots : List (List Int))
    (h : checkAxisAux margin rate bias curLen rows pots = true)
    (cs : List Nat) (hcl : cs.length = rows.length) (hcb : ∀ c, c ∈ cs → c < 7)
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
          have hc7 : c < 7 := hcb c (List.Mem.head _)
          have hst := checkRowShift_sound hshift z c hzl (by rw [hrl]; exact hc7)
          have hz_next : z + c < q.length := by omega
          have hacc_next : acc + nthD r c 0 ≤ nthD q (z + c) 0 := by omega
          have hih := ih (curLen + 6) (q :: qs) hrest cs' (by simp at hcl; exact hcl)
            (fun x hx => hcb x (List.Mem.tail _ hx)) (acc + nthD r c 0) (z + c)
            ⟨q, qs, rfl, hz_next, hacc_next⟩
          have hzc : z + c + sumListNat cs' = z + sumListNat (c :: cs') := by
            simp only [sumListNat]; omega
          have hsr : acc + nthD r c 0 + sumAxisRows rs cs' = acc + sumAxisRows (r :: rs) (c :: cs') := by
            simp only [sumAxisRows]; omega
          rw [hzc, hsr] at hih
          exact hih

theorem checkAxisAux_rows_nonneg (margin rate bias : Int) (curLen : Nat)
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
        | succ k => exact ih (curLen + 6) (q :: qs) h.2 k y

theorem checkAxis_bound {margin rate bias : Int} {rows pots : List (List Int)}
    (h : checkAxis margin rate bias rows pots = true)
    (cs : List Nat) (hcl : cs.length = rows.length) (hcb : ∀ c, c ∈ cs → c < 7) :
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

theorem checkAxis_rows_nonneg {margin rate bias : Int} {rows pots : List (List Int)}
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

theorem sumAxisRows_eq_range (rows : List (List Int)) (free : List Nat) (getC : Nat → Nat)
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

theorem sumCoord_free_eq (free : List Nat) (getC : Nat → Nat) :
    sumFN (fun i => coord (getC i)) free =
      2 * (sumListNat (free.map getC) : Int) - (free.length : Int) * 6 := by
  induction free with
  | nil => simp [sumFN, sumListNat]
  | cons a as ih =>
    simp only [sumFN, coord, List.map_cons, sumListNat, List.length_cons]
    have hih : sumFN (fun i => 2 * (getC i : Int) - 6) as =
        2 * (sumListNat (as.map getC) : Int) - (as.length : Int) * 6 := ih
    omega

/-! ## Frozen Pin Lookup & Group Check -/

def lookupPin (pins : List (Nat × Nat)) (i : Nat) : Option Nat :=
  match pins with
  | [] => none
  | (k, v) :: rest => if k == i then some v else lookupPin rest i

theorem lookupPin_sound {pins : List (Nat × Nat)} {q : Nat → Nat}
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

def frozenSumCoord (pins : List (Nat × Nat)) (frozen : List Nat) (getC : Nat → Int) : Int :=
  match frozen with
  | [] => 0
  | i :: is =>
    match lookupPin pins i with
    | some s => getC s + frozenSumCoord pins is getC
    | none => 0

def allPinned (pins : List (Nat × Nat)) (frozen : List Nat) : Bool :=
  frozen.all (fun i => (lookupPin pins i).isSome)

theorem frozenSumCoord_eq {pins : List (Nat × Nat)} {q : Nat → Nat}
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

def checkGroup (d : Nat) (free frozen : List Nat) : Bool :=
  decide (1 < 49 / d) &&
  decide (d ≤ 24) &&
  let u := free ++ frozen
  isNodupB u &&
  (u.length == (groupList d).length) &&
  u.all (fun i => decide (i < 49) && ((i + 1) % d == 0))

theorem checkGroup_sound {d : Nat} {free frozen : List Nat}
    (h : checkGroup d free frozen = true) :
    1 < 49 / d ∧ d ≤ 24 ∧ free.Nodup ∧ frozen.Nodup ∧
    (∀ i, i ∈ free → i < 49) ∧
    (∀ i, i ∈ frozen → i < 49) ∧
    (∀ f : Nat → Int, sumFN f (groupList d) = sumFN f free + sumFN f frozen) := by
  simp only [checkGroup, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hmany, hd24⟩, ⟨hndB, hlen⟩, hall⟩
  have hnd : (free ++ frozen).Nodup := isNodupB_sound hndB
  have hflt : ∀ i, i ∈ free ++ frozen → i < 49 := by
    intro i hi
    have hm := all_mem hall hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1
  have hsub : ∀ i, i ∈ free ++ frozen → i ∈ groupList d := by
    intro i hi
    have hm := all_mem hall hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hm.1, beq_iff_eq.mpr hm.2⟩
  refine ⟨hmany, hd24, (List.nodup_append.mp hnd).1, (List.nodup_append.mp hnd).2.1,
    fun i hi => hflt i (List.mem_append_left _ hi),
    fun i hi => hflt i (List.mem_append_right _ hi), fun f => ?_⟩
  have heq : sumFN f (free ++ frozen) = sumFN f (groupList d) :=
    sumFN_nodup_subset_eq hnd (List.Pairwise.filter _ List.nodup_range) hlen hsub
  rw [← heq, sumFN_append]

/-! ## `AnyBand` (0, 1, 2, 3 Free Multiples) -/

def lookupInt (tbl : List (Nat × Int)) (s : Nat) : Int :=
  match tbl with
  | [] => 0
  | (k, v) :: rest => if k == s then v else lookupInt rest s

def allNonnegTbl (tbl : List (Nat × Int)) : Bool :=
  tbl.all (fun p => decide (0 ≤ p.2))

theorem lookupInt_nonneg {tbl : List (Nat × Int)} (h : allNonnegTbl tbl = true) (s : Nat) :
    0 ≤ lookupInt tbl s := by
  induction tbl with
  | nil => exact Int.le_refl 0
  | cons p rest ih =>
    simp only [allNonnegTbl, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lookupInt
    split
    · exact h.1
    · exact ih h.2

def checkPairs2 (rate Z0 Z1 margin : Int) (rA rB : List (Nat × Int)) : Bool :=
  rA.all fun (s, va) =>
    let sx := s / 7; let sy := s % 7
    rB.all fun (t, vb) =>
      if s == t then true else
      let dx : Int := 2 * ((sx + t / 7 : Nat) : Int) - 12 + Z0
      let dy : Int := 2 * ((sy + t % 7 : Nat) : Int) - 12 + Z1
      decide (va + vb ≤ margin + rate * (dx * dx + dy * dy))

theorem checkPairs2_sound {rate Z0 Z1 margin : Int} {rA rB : List (Nat × Int)}
    (h : checkPairs2 rate Z0 Z1 margin rA rB = true)
    {s t : Nat} (hne : s ≠ t) (hs : s ∈ rA.map Prod.fst) (ht : t ∈ rB.map Prod.fst) :
    lookupInt rA s + lookupInt rB t ≤
      margin + rate *
        ((2 * ((s / 7 + t / 7 : Nat) : Int) - 12 + Z0) * (2 * ((s / 7 + t / 7 : Nat) : Int) - 12 + Z0) +
         (2 * ((s % 7 + t % 7 : Nat) : Int) - 12 + Z1) * (2 * ((s % 7 + t % 7 : Nat) : Int) - 12 + Z1)) := by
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

def check3AB (rA rB : List (Nat × Int)) (potAB : List (List Int)) : Bool :=
  rA.all fun (s, va) =>
    let sx := s / 7; let sy := s % 7
    rB.all fun (t, vb) =>
      if s == t then true else
      let pv := nthD (nthD potAB (sx + t / 7) []) (sy + t % 7) (-1)
      decide (0 ≤ pv) && decide (va + vb ≤ pv)

def check3C (rate Z0 Z1 margin : Int) (potAB : List (List Int)) (rC : List (Nat × Int)) : Bool :=
  let rec goRows (px : Nat) : List (List Int) → Bool
    | [] => true
    | row :: rows =>
      let rec goCols (py : Nat) : List Int → Bool
        | [] => true
        | pv :: pvs =>
          let ok := if decide (pv < 0) then true else
            rC.all fun (u, vc) =>
              let dx : Int := 2 * ((px + u / 7 : Nat) : Int) - 18 + Z0
              let dy : Int := 2 * ((py + u % 7 : Nat) : Int) - 18 + Z1
              decide (pv + vc ≤ margin + rate * (dx * dx + dy * dy))
          ok && goCols (py + 1) pvs
      goCols 0 row && goRows (px + 1) rows
  goRows 0 potAB

theorem find_lookupInt_mem : ∀ (tbl : List (Nat × Int)) (k : Nat),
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

def check3Cols (rate Z0 Z1 margin : Int) (rC : List (Nat × Int)) (px py : Nat) : List Int → Bool
  | [] => true
  | pv :: pvs =>
    let ok := if pv < 0 then true else
      rC.all fun (u, vc) =>
        let dx : Int := 2 * ((px + u / 7 : Nat) : Int) - 18 + Z0
        let dy : Int := 2 * ((py + u % 7 : Nat) : Int) - 18 + Z1
        decide (pv + vc ≤ margin + rate * (dx * dx + dy * dy))
    ok && check3Cols rate Z0 Z1 margin rC px (py + 1) pvs

def check3Rows (rate Z0 Z1 margin : Int) (rC : List (Nat × Int)) (px : Nat) : List (List Int) → Bool
  | [] => true
  | row :: rows =>
    check3Cols rate Z0 Z1 margin rC px 0 row &&
    check3Rows rate Z0 Z1 margin rC (px + 1) rows

theorem check3Cols_sound {rate Z0 Z1 margin : Int} {rC : List (Nat × Int)}
    {px py0 : Nat} {row : List Int}
    (h : check3Cols rate Z0 Z1 margin rC px py0 row = true)
    {py : Nat} (hpy : py < row.length) (hpv : 0 ≤ nthD row py (-1))
    {u : Nat} (hu : u ∈ rC.map Prod.fst) :
    nthD row py (-1) + lookupInt rC u ≤ margin + rate *
      ((2 * ((px + u / 7 : Nat) : Int) - 18 + Z0) * (2 * ((px + u / 7 : Nat) : Int) - 18 + Z0) +
       (2 * ((py0 + py + u % 7 : Nat) : Int) - 18 + Z1) * (2 * ((py0 + py + u % 7 : Nat) : Int) - 18 + Z1)) := by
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

theorem check3Rows_sound {rate Z0 Z1 margin : Int} {rC : List (Nat × Int)}
    {px0 : Nat} {potAB : List (List Int)}
    (h : check3Rows rate Z0 Z1 margin rC px0 potAB = true)
    {px py : Nat} (hpx : px < potAB.length) (hpy : py < (nthD potAB px []).length)
    (hpv : 0 ≤ nthD (nthD potAB px []) py (-1))
    {u : Nat} (hu : u ∈ rC.map Prod.fst) :
    nthD (nthD potAB px []) py (-1) + lookupInt rC u ≤ margin + rate *
      ((2 * ((px0 + px + u / 7 : Nat) : Int) - 18 + Z0) * (2 * ((px0 + px + u / 7 : Nat) : Int) - 18 + Z0) +
       (2 * ((py + u % 7 : Nat) : Int) - 18 + Z1) * (2 * ((py + u % 7 : Nat) : Int) - 18 + Z1)) := by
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

inductive BandAny where
  | b0 (d : Nat) (rate Z0 Z1 : Int) (frozen : List Nat)
  | b1 (d : Nat) (rate bX bY : Int) (free frozen : List Nat)
       (rX rY pX pY : List (List Int)) (mX mY : Int)
  | b2 (d : Nat) (rate Z0 Z1 margin : Int) (a b : Nat) (frozen : List Nat)
       (rA rB : List (Nat × Int))
  | b3 (d : Nat) (rate Z0 Z1 margin : Int) (a b c : Nat) (frozen : List Nat)
       (rA rB rC : List (Nat × Int)) (potAB : List (List Int))

def BandAny.d : BandAny → Nat
  | .b0 d _ _ _ _ => d
  | .b1 d _ _ _ _ _ _ _ _ _ _ _ => d
  | .b2 d _ _ _ _ _ _ _ _ _ => d
  | .b3 d _ _ _ _ _ _ _ _ _ _ _ _ => d

def BandAny.margin : BandAny → Int
  | .b0 _ rate Z0 Z1 _ => -rate * (Z0 * Z0 + Z1 * Z1)
  | .b1 _ _ _ _ _ _ _ _ _ _ mX mY => mX + mY
  | .b2 _ _ _ _ m _ _ _ _ _ => m
  | .b3 _ _ _ _ m _ _ _ _ _ _ _ _ => m

def BandAny.freeLabels : BandAny → List Nat
  | .b0 _ _ _ _ _ => []
  | .b1 _ _ _ _ free _ _ _ _ _ _ _ => free
  | .b2 _ _ _ _ _ a b _ _ _ => [a, b]
  | .b3 _ _ _ _ _ a b c _ _ _ _ _ => [a, b, c]

def BandAny.grant (band : BandAny) (i s : Nat) : Int :=
  match band with
  | .b0 _ _ _ _ _ => 0
  | .b1 _ _ _ _ free _ rX rY _ _ _ _ =>
    let rec go (f : List Nat) (xs ys : List (List Int)) : Int :=
      match f, xs, ys with
      | k :: ks, rx :: rxs, ry :: rys =>
        if k == i then nthD rx (s / 7) 0 + nthD ry (s % 7) 0 else go ks rxs rys
      | _, _, _ => 0
    go free rX rY
  | .b2 _ _ _ _ _ a b _ rA rB =>
    (if i == a then lookupInt rA s else 0) + (if i == b then lookupInt rB s else 0)
  | .b3 _ _ _ _ _ a b c _ rA rB rC _ =>
    (if i == a then lookupInt rA s else 0) +
    (if i == b then lookupInt rB s else 0) +
    (if i == c then lookupInt rC s else 0)

def checkDomCovers (domL : List (List Nat)) (i : Nat) (tbl : List (Nat × Int)) : Bool :=
  (nthD domL i []).all (fun s => (tbl.map Prod.fst).contains s)

theorem checkDomCovers_sound {domL : List (List Nat)} {i : Nat} {tbl : List (Nat × Int)}
    (h : checkDomCovers domL i tbl = true) {s : Nat} (hs : s ∈ nthD domL i []) :
    s ∈ tbl.map Prod.fst :=
  (contains_eq_true_iff _ _).mp (all_mem h hs)

def BandAny.verify (pins : List (Nat × Nat)) (domL : List (List Nat)) (scale : Int) : BandAny → Bool
  | .b0 d rate Z0 Z1 frozen =>
    (rate == scale * nthD phi7 d 0) &&
    checkGroup d [] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord (s / 7))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord (s % 7)))
  | .b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    (rate == scale * nthD phi7 d 0) &&
    checkGroup d free frozen &&
    allPinned pins frozen &&
    (bX == frozenSumCoord pins frozen (fun s => coord (s / 7)) - (free.length : Int) * 6) &&
    (bY == frozenSumCoord pins frozen (fun s => coord (s % 7)) - (free.length : Int) * 6) &&
    (rX.length == free.length) && (rY.length == free.length) &&
    checkAxis mX rate bX rX pX && checkAxis mY rate bY rY pY
  | .b2 d rate Z0 Z1 margin a b frozen rA rB =>
    (rate == scale * nthD phi7 d 0) &&
    checkGroup d [a, b] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord (s / 7))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord (s % 7))) &&
    allNonnegTbl rA && allNonnegTbl rB &&
    checkDomCovers domL a rA && checkDomCovers domL b rB &&
    checkPairs2 rate Z0 Z1 margin rA rB
  | .b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    (rate == scale * nthD phi7 d 0) &&
    checkGroup d [a, b, c] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord (s / 7))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord (s % 7))) &&
    allNonnegTbl rA && allNonnegTbl rB && allNonnegTbl rC &&
    checkDomCovers domL a rA && checkDomCovers domL b rB && checkDomCovers domL c rC &&
    (potAB.length == 13) && potAB.all (fun row => row.length == 13) &&
    check3AB rA rB potAB && check3Rows rate Z0 Z1 margin rC 0 potAB




/-!
# Soundness Theorems for `DelacorteCore` (`checkS1`, `checkS2`, `BandAny.verify_sound`)

Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/



/-! ## `BandAny.grant` helper and soundness -/

def grant1Go (i s : Nat) : List Nat → List (List Int) → List (List Int) → Int
  | k :: ks, rx :: rxs, ry :: rys =>
    if k == i then nthD rx (s / 7) 0 + nthD ry (s % 7) 0 else grant1Go i s ks rxs rys
  | _, _, _ => 0

theorem BandAny_grant_b1_eq (d : Nat) (rate bX bY : Int) (free frozen : List Nat)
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

theorem grant1Go_nonneg {i s : Nat} {free : List Nat} {rX rY : List (List Int)}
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
        · have h1 := hx 0 (s / 7)
          have h2 := hy 0 (s % 7)
          simp only [nthD] at h1 h2
          omega
        · exact ih (fun j y => hx (j + 1) y) (fun j y => hy (j + 1) y)

theorem sumFN_grant1Go (q : Nat → Nat) (free : List Nat) (rX rY : List (List Int))
    (hnd : free.Nodup) (hflt : ∀ i, i ∈ free → i < 49)
    (hrxL : rX.length = free.length) (hryL : rY.length = free.length) :
    sumFN (fun i => grant1Go i (q i) free rX rY) (List.range 49) =
      sumAxisRows rX (free.map (fun i => q i / 7)) +
      sumAxisRows rY (free.map (fun i => q i % 7)) := by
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
  have hsub_eq : sumFN (fun i => grant1Go i (q i) free rX rY) (List.range 49) =
      sumFN (fun i => grant1Go i (q i) free rX rY) free := by
    -- Filter range 49 to elements in free (same as free by nodup + same length)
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
    rw [hsplit (List.range 49)]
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
        have htail : sumFN (fun i => if k == i then nthD rx (q i / 7) 0 + nthD ry (q i % 7) 0
            else grant1Go i (q i) ks rxs rys) ks =
          sumFN (fun i => grant1Go i (q i) ks rxs rys) ks := by
          apply sumFN_congr
          intro i hi
          have hne : k ≠ i := fun heq => hk_not (heq ▸ hi)
          simp [beq_false_of_ne hne]
        rw [htail, ih rxs rys hnd_ks (fun x hx => hflt x (List.Mem.tail _ hx))
          (by simp at hrxL; exact hrxL) (by simp at hryL; exact hryL)]
        omega

theorem sumFN_ite_eq {m : Nat} (k : Nat) (hk : k < m) (f : Nat → Int) :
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

theorem BandAny_grant_nonneg {pins : List (Nat × Nat)} {domL : List (List Nat)} {scale : Int}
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

theorem BandAny_verify_sound {pins : List (Nat × Nat)} {domL : List (List Nat)} {scale : Int}
    {band : BandAny} (hv : band.verify pins domL scale = true)
    (q : Bij49) (ob : ObeysPins pins q.f)
    (hdom : ∀ i, i < 49 → q.f i ∈ nthD domL i []) :
    band.d ≤ 24 ∧
    sumFN (fun i => band.grant i (q.f i)) (List.range 49) ≤
      band.margin + scale * penalty7 q.f band.d := by
  cases band with
  | b0 d rate Z0 Z1 frozen =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩
    obtain ⟨hmany, hd24, _, _, _, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hfx : sumFN (fun i => coord (q.f i / 7)) (groupList d) = Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 7)) = sumFN (fun i => coord (q.f i / 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 7)) hpin
      rw [hgrpSum, sumFN, ← hfz, hZ0]; omega
    have hfy : sumFN (fun i => coord (q.f i % 7)) (groupList d) = Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 7)) = sumFN (fun i => coord (q.f i % 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 7)) hpin
      rw [hgrpSum, sumFN, ← hfz, hZ1]; omega
    refine ⟨hd24, ?_⟩
    simp only [BandAny.grant, sumFN_zero, BandAny.margin, BandAny.d, penalty7, if_pos hmany, hfx, hfy]
    rw [hrate, Int.neg_mul, ← Int.mul_assoc]
    omega
  | b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hbX⟩, hbY⟩, hrxL⟩, hryL⟩, haxX⟩, haxY⟩
    obtain ⟨hmany, hd24, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hbx := checkAxis_bound haxX (free.map (fun i => q.f i / 7))
      (by simp [hrxL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
          have := q.flt i (hflt i hi); omega)
    have hby := checkAxis_bound haxY (free.map (fun i => q.f i % 7))
      (by simp [hryL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
          exact Nat.mod_lt _ (by decide))
    have hsumX : sumFN (fun i => coord (q.f i / 7)) (groupList d) =
        bX + 2 * (sumListNat (free.map (fun i => q.f i / 7)) : Int) := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 7)) = sumFN (fun i => coord (q.f i / 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 7)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbX]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 7)) (groupList d) =
        bY + 2 * (sumListNat (free.map (fun i => q.f i % 7)) : Int) := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 7)) = sumFN (fun i => coord (q.f i % 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 7)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbY]; omega
    refine ⟨hd24, ?_⟩
    rw [sumFN_congr (g := fun i => grant1Go i (q.f i) free rX rY) (fun i _ => BandAny_grant_b1_eq ..)]
    rw [sumFN_grant1Go q.f free rX rY hnd hflt hrxL hryL]
    simp only [BandAny.margin, BandAny.d, penalty7, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hbx hby
    rw [Int.mul_add, Int.mul_add]
    omega
  | b2 d rate Z0 Z1 margin a b frozen rA rB =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩, _⟩, _⟩, hcovA⟩, hcovB⟩, hpairs⟩
    obtain ⟨hmany, hd24, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have ha_lt : a < 49 := hflt a (List.Mem.head _)
    have hb_lt : b < 49 := hflt b (List.Mem.tail _ (List.Mem.head _))
    have hab : a ≠ b := fun heq => by
      have := (List.nodup_cons.mp hnd).1; exact this (heq ▸ List.Mem.head _)
    have hqne : q.f a ≠ q.f b := fun heq => hab (by
      have := congrArg q.inv heq; rwa [q.li a ha_lt, q.li b hb_lt] at this)
    have hAs := checkDomCovers_sound hcovA (hdom a ha_lt)
    have hBt := checkDomCovers_sound hcovB (hdom b hb_lt)
    have hle := checkPairs2_sound hpairs hqne hAs hBt
    have hsumX : sumFN (fun i => coord (q.f i / 7)) (groupList d) =
        2 * ((q.f a / 7 + q.f b / 7 : Nat) : Int) - 12 + Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 7)) = sumFN (fun i => coord (q.f i / 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 7)) hpin
      rw [hgrpSum, ← hfz, hZ0]
      simp only [sumFN, coord, Int.natCast_add]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 7)) (groupList d) =
        2 * ((q.f a % 7 + q.f b % 7 : Nat) : Int) - 12 + Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 7)) = sumFN (fun i => coord (q.f i % 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 7)) hpin
      rw [hgrpSum, ← hfz, hZ1]
      simp only [sumFN, coord, Int.natCast_add]; omega
    refine ⟨hd24, ?_⟩
    simp only [BandAny.grant, sumFN_add, sumFN_ite_eq a ha_lt, sumFN_ite_eq b hb_lt,
      BandAny.margin, BandAny.d, penalty7, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hle
    omega
  | b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩, _⟩, _⟩, _⟩, hcovA⟩, hcovB⟩, hcovC⟩, hpL⟩, hrowL⟩, h3ab⟩, h3c⟩
    obtain ⟨hmany, hd24, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have ha_lt : a < 49 := hflt a (List.Mem.head _)
    have hb_lt : b < 49 := hflt b (List.Mem.tail _ (List.Mem.head _))
    have hc_lt : c < 49 := hflt c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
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
    let px := q.f a / 7 + q.f b / 7
    let py := q.f a % 7 + q.f b % 7
    have hqa := q.flt a ha_lt; have hqb := q.flt b hb_lt
    have hpx_lt : px < potAB.length := by omega
    have hrow_b : ((nthD potAB px []).length == 13) = true :=
      all_mem (p := fun row => row.length == 13) hrowL (mem_nthD potAB px [] hpx_lt)
    have hrow_len : (nthD potAB px []).length = 13 := beq_iff_eq.mp hrow_b
    have hpy_lt : py < (nthD potAB px []).length := by rw [hrow_len]; omega
    have hpu := check3Rows_sound h3c hpx_lt hpy_lt hpair_mem.1 hCu
    simp only [Nat.zero_add] at hpu
    have hsumX : sumFN (fun i => coord (q.f i / 7)) (groupList d) =
        2 * ((px + q.f c / 7 : Nat) : Int) - 18 + Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s / 7)) = sumFN (fun i => coord (q.f i / 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s / 7)) hpin
      rw [hgrpSum, ← hfz, hZ0]
      simp only [sumFN, coord, px, Int.natCast_add]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 7)) (groupList d) =
        2 * ((py + q.f c % 7 : Nat) : Int) - 18 + Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord (s % 7)) = sumFN (fun i => coord (q.f i % 7)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord (s % 7)) hpin
      rw [hgrpSum, ← hfz, hZ1]
      simp only [sumFN, coord, py, Int.natCast_add]; omega
    refine ⟨hd24, ?_⟩
    simp only [BandAny.grant, sumFN_add, sumFN_ite_eq a ha_lt, sumFN_ite_eq b hb_lt,
      sumFN_ite_eq c hc_lt, BandAny.margin, BandAny.d, penalty7, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hpu
    dsimp only [px, py] at hpu hpair_mem ⊢
    omega

/-! ## Fast Stage-1 / Pure-S1 / Confinement Checker (`checkS1`) -/

structure Band1 where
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

def Band1.grantAt (b : Band1) (j s : Nat) : Int :=
  nthD (nthD b.rX j []) (s / 7) 0 + nthD (nthD b.rY j []) (s % 7) 0

def Band1.sumGrants (b : Band1) (q : Nat → Nat) : Int :=
  sumFN (fun j => b.grantAt j (q (nthD b.free j 0))) (List.range b.free.length)

def Band1.verify (b : Band1) (pins : List (Nat × Nat)) (scale : Int) : Bool :=
  (b.rate == scale * nthD phi7 b.d 0) &&
  checkGroup b.d b.free b.frozen &&
  allPinned pins b.frozen &&
  (b.bX == frozenSumCoord pins b.frozen (fun s => coord (s / 7)) - (b.free.length : Int) * 6) &&
  (b.bY == frozenSumCoord pins b.frozen (fun s => coord (s % 7)) - (b.free.length : Int) * 6) &&
  (b.rX.length == b.free.length) && (b.rY.length == b.free.length) &&
  checkAxis b.mX b.rate b.bX b.rX b.pX && checkAxis b.mY b.rate b.bY b.rY b.pY

def addList7 : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addList7 xs ys
  | _, _ => []

def zeroList7 : List Int := [0,0,0,0,0,0,0]

theorem nthD_zeroList7 (k : Nat) : nthD zeroList7 k 0 = 0 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

theorem nthD_addList7 (xs ys : List Int) (hx : xs.length = 7) (hy : ys.length = 7) (k : Nat) :
    nthD (addList7 xs ys) k 0 = nthD xs k 0 + nthD ys k 0 := by
  have go : ∀ (a b : List Int), a.length = b.length → ∀ j,
      nthD (addList7 a b) j 0 = nthD a j 0 + nthD b j 0 := by
    intro a b hab j
    induction a generalizing b j with
    | nil =>
      cases b with | nil => cases j <;> simp [addList7, nthD] | cons _ _ => cases hab
    | cons u us ih =>
      cases b with
      | nil => cases hab
      | cons v vs =>
        cases j with
        | zero => rfl
        | succ m => exact ih vs (by simp at hab; exact hab) m
  exact go xs ys (by omega) k

def menuFeeXY (bands : List Band1) (menu : List (Nat × Nat)) : List Int × List Int :=
  match menu with
  | [] => (zeroList7, zeroList7)
  | (bid, slot) :: rest =>
    let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
    let (rx, ry) := menuFeeXY bands rest
    (addList7 (nthD b.rX slot zeroList7) rx, addList7 (nthD b.rY slot zeroList7) ry)

def menuFeeAt (bands : List Band1) (menu : List (Nat × Nat)) (s : Nat) : Int :=
  match menu with
  | [] => 0
  | (bid, slot) :: rest =>
    let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
    b.grantAt slot s + menuFeeAt bands rest s

theorem menuFeeXY_len (bands : List Band1) (menu : List (Nat × Nat))
    (hrx : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 7)
    (hry : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 7)
    (hmb : ∀ p, p ∈ menu → p.1 < bands.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rX.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rY.length) :
    (menuFeeXY bands menu).1.length = 7 ∧ (menuFeeXY bands menu).2.length = 7 := by
  induction menu with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    cases p with
    | mk bid slot =>
      have hp := hmb (bid, slot) (List.Mem.head _)
      let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
      have hb_mem : b ∈ bands := mem_nthD bands bid _ hp.1
      have hrlX : (nthD b.rX slot zeroList7).length = 7 := hrx b hb_mem _ (mem_nthD b.rX slot zeroList7 hp.2.1)
      have hrlY : (nthD b.rY slot zeroList7).length = 7 := hry b hb_mem _ (mem_nthD b.rY slot zeroList7 hp.2.2)
      have hrest := ih (fun x hx => hmb x (List.Mem.tail _ hx))
      have hlen_add : ∀ (u v : List Int), u.length = 7 → v.length = 7 → (addList7 u v).length = 7 := by
        intro u v hu hv
        match u, v, hu, hv with
        | [_,_,_,_,_,_,_], [_,_,_,_,_,_,_], rfl, rfl => rfl
      simp only [menuFeeXY]
      exact ⟨hlen_add _ _ hrlX hrest.1, hlen_add _ _ hrlY hrest.2⟩

theorem menuFeeXY_eq (bands : List Band1) (menu : List (Nat × Nat))
    (hrx : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 7)
    (hry : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 7)
    (hmb : ∀ p, p ∈ menu → p.1 < bands.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rX.length ∧
      p.2 < (nthD bands p.1 ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩).rY.length)
    (s : Nat) :
    nthD (menuFeeXY bands menu).1 (s / 7) 0 + nthD (menuFeeXY bands menu).2 (s % 7) 0 =
    menuFeeAt bands menu s := by
  induction menu with
  | nil => simp [menuFeeXY, menuFeeAt, nthD_zeroList7]
  | cons p rest ih =>
    cases p with
    | mk bid slot =>
      have hp := hmb (bid, slot) (List.Mem.head _)
      let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
      have hb_mem : b ∈ bands := mem_nthD bands bid _ hp.1
      have hrlX : (nthD b.rX slot zeroList7).length = 7 := hrx b hb_mem _ (mem_nthD b.rX slot zeroList7 hp.2.1)
      have hrlY : (nthD b.rY slot zeroList7).length = 7 := hry b hb_mem _ (mem_nthD b.rY slot zeroList7 hp.2.2)
      have hrestL := menuFeeXY_len bands rest hrx hry (fun x hx => hmb x (List.Mem.tail _ hx))
      have hrestEq := ih (fun x hx => hmb x (List.Mem.tail _ hx))
      have hnth_dflt : ∀ (rs : List (List Int)) (sl : Nat), sl < rs.length →
          nthD rs sl zeroList7 = nthD rs sl [] := by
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
        rw [nthD_addList7 _ _ hrlX hrestL.1, nthD_addList7 _ _ hrlY hrestL.2,
            hnth_dflt _ slot hp.2.1, hnth_dflt _ slot hp.2.2]
        dsimp only
        omega

def take7 {α : Type} : List α → List α × List α
  | a0::a1::a2::a3::a4::a5::a6::rest => ([a0,a1,a2,a3,a4,a5,a6], rest)
  | xs => (xs, [])

-- Pass `rads` row `[rx^2 + 64, ...]` directly! Zero multiplication in inner loop!
def check7ColsR (scale w : Int) (gap : Int) (forbMask domMask : Nat) (s0 : Nat)
    (rfx : Int) (rx2 : Int) : List Int → List Int → List Bool → List Int → Bool
  | [], [], [], [] => true
  | fy :: fys, col :: cols, fr :: frs, cy2 :: cy2s =>
    let ok := if fr && !(forbMask.testBit s0) then
      let sl := rfx + col + fy - scale * (w * (rx2 + cy2))
      decide (0 ≤ sl) && (decide (gap < sl) || domMask.testBit s0)
    else true
    ok && check7ColsR scale w gap forbMask domMask (s0 + 1) rfx rx2 fys cols frs cy2s
  | _, _, _, _ => false

def cy2List : List Int := [36, 16, 4, 0, 4, 16, 36]

theorem cy2List_eq (c : Nat) (hc : c < 7) : nthD cy2List c 0 = coord c * coord c := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem check7ColsR_sound {scale w gap : Int} {forbMask domMask s0 : Nat} {rfx rx2 : Int}
    {fys cols : List Int} {frs : List Bool} {cy2s : List Int}
    (h : check7ColsR scale w gap forbMask domMask s0 rfx rx2 fys cols frs cy2s = true)
    {c : Nat} (hc : c < fys.length)
    (hfr : nthD frs c false = true) (hfb : forbMask.testBit (s0 + c) = false) :
    let sl := rfx + nthD cols c 0 + nthD fys c 0 - scale * (w * (rx2 + nthD cy2s c 0))
    0 ≤ sl ∧ (sl ≤ gap → domMask.testBit (s0 + c) = true) := by
  induction fys generalizing cols frs cy2s s0 c with
  | nil => cases hc
  | cons fy fys ih =>
    cases cols with
    | nil => simp [check7ColsR] at h
    | cons col cols =>
      cases frs with
      | nil => simp [check7ColsR] at h
      | cons fr frs =>
        cases cy2s with
        | nil => simp [check7ColsR] at h
        | cons cy2 cy2s =>
          unfold check7ColsR at h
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

def check7RowsR (scale w row gap : Int) (forbMask domMask : Nat) (r0 : Nat)
    (fx fy : List Int) (cols : List Int) (frees : List Bool) : Bool :=
  match fx with
  | [] => true
  | fxr :: fxrs =>
    let (c7, crest) := take7 cols
    let (f7, frest) := take7 frees
    let rx := coord r0
    check7ColsR scale w gap forbMask domMask (7 * r0) (row + fxr) (rx * rx) fy c7 f7 cy2List &&
    check7RowsR scale w row gap forbMask domMask (r0 + 1) fxrs fy crest frest

theorem take7_nthD {α : Type} (xs : List α) (dflt : α) (c : Nat) (hc : c < 7) :
    nthD (take7 xs).1 c dflt = nthD xs c dflt ∧
    ∀ k, nthD (take7 xs).2 k dflt = nthD xs (7 + k) dflt := by
  match xs with
  | a0::a1::a2::a3::a4::a5::a6::rest =>
    refine ⟨?_, fun k => ?_⟩
    · match c, hc with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    · have : 7 + k = k + 7 := by omega
      rw [this]; rfl
  | [] => exact ⟨rfl, fun _ => rfl⟩
  | [a0] => exact ⟨rfl, fun k => by have h : 7 + k = k + 7 := by omega
                                    rw [h]; rfl⟩
  | [a0,a1] => exact ⟨rfl, fun k => by have h : 7 + k = k + 7 := by omega
                                       rw [h]; rfl⟩
  | [a0,a1,a2] => exact ⟨rfl, fun k => by have h : 7 + k = k + 7 := by omega
                                          rw [h]; rfl⟩
  | [a0,a1,a2,a3] => exact ⟨rfl, fun k => by have h : 7 + k = k + 7 := by omega
                                             rw [h]; rfl⟩
  | [a0,a1,a2,a3,a4] => exact ⟨rfl, fun k => by have h : 7 + k = k + 7 := by omega
                                                rw [h]; rfl⟩
  | [a0,a1,a2,a3,a4,a5] => exact ⟨rfl, fun k => by have h : 7 + k = k + 7 := by omega
                                                   rw [h]; rfl⟩

theorem check7RowsR_sound {scale w row gap : Int} {forbMask domMask r0 : Nat}
    {fx fy cols : List Int} {frees : List Bool}
    (h : check7RowsR scale w row gap forbMask domMask r0 fx fy cols frees = true)
    (hfy : fy.length = 7)
    {r c : Nat} (hr : r < fx.length) (hc : c < 7)
    (hfr : nthD frees (7 * r + c) false = true)
    (hfb : forbMask.testBit (7 * (r0 + r) + c) = false) :
    let sl := row + nthD cols (7 * r + c) 0 + (nthD fx r 0 + nthD fy c 0) -
      scale * (w * (coord (r0 + r) * coord (r0 + r) + coord c * coord c))
    0 ≤ sl ∧ (sl ≤ gap → domMask.testBit (7 * (r0 + r) + c) = true) := by
  induction fx generalizing r0 cols frees r with
  | nil => cases hr
  | cons fxr fxrs ih =>
    simp only [check7RowsR, Bool.and_eq_true] at h
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, nthD] at hfr hfb ⊢
      have htC := take7_nthD cols 0 c hc
      have htF := take7_nthD frees false c hc
      have hres := check7ColsR_sound h.1 (by omega) (by rw [htF.1]; exact hfr) hfb
      rw [htC.1, cy2List_eq c hc] at hres
      have heq : row + fxr + nthD cols c 0 + nthD fy c 0 -
          scale * (w * (coord r0 * coord r0 + coord c * coord c)) =
          row + nthD cols c 0 + (fxr + nthD fy c 0) -
          scale * (w * (coord r0 * coord r0 + coord c * coord c)) := by omega
      rwa [heq] at hres
    | succ k =>
      have hidx : 7 + (7 * k + c) = 7 * (k + 1) + c := by omega
      have hpos : 7 * (r0 + 1 + k) + c = 7 * (r0 + (k + 1)) + c := by omega
      have hrr : r0 + 1 + k = r0 + (k + 1) := by omega
      have htC := take7_nthD cols 0 c hc
      have htF := take7_nthD frees false c hc
      have hk := ih h.2 (Nat.lt_of_succ_lt_succ hr)
        (by rw [htF.2, hidx]; exact hfr)
        (by rwa [hpos])
      rw [htC.2, hidx, hrr] at hk
      exact hk

/-! ## Complete `checkS1` and `checkS1_sound` -/

def buildFreeCells (pins : List (Nat × Nat)) : List Bool :=
  (List.range 49).map (fun s => !(pins.any (fun p => p.2 == s)))

theorem lookupPin_none_of_not_pinned {pins : List (Nat × Nat)} {i : Nat}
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

theorem buildFreeCells_eq {pins : List (Nat × Nat)} {q : Nat → Nat}
    (ob : ObeysPins pins q) (i : Nat) (hi : i < 49)
    (hqi : q i < 49)
    (hinj : ∀ a b, a < 49 → b < 49 → q a = q b → a = b)
    (hpins_lt : ∀ p, p ∈ pins → p.1 < 49)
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
  rw [hnth _ _ _ (by simp; exact hqi), hrange 49 (q i) hqi]
  simp only [Bool.not_eq_true', List.any_eq_false]
  intro p hp
  have hneq_i : p.1 ≠ i := lookupPin_none_of_not_pinned hnp p hp
  have hqp : q p.1 = p.2 := ob p hp
  have hne : p.2 ≠ q i := fun heq => hneq_i (hinj p.1 i (hpins_lt p hp) hi (hqp.trans heq))
  simp [beq_false_of_ne hne]

/-! ## Complete `checkS1` and `checkS1_sound` -/

def checkBands1 (pins : List (Nat × Nat)) (scale : Int) (bands : List Band1) : Bool :=
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify pins scale)

def checkMenu1 (bands : List Band1) (menu : List (List (Nat × Nat))) : Bool :=
  (menu.length == 49) &&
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

-- Non-nested checkMenu1Aux for crisp induction
def checkMenu1Aux (bands : List Band1) (i : Nat) : List (List (Nat × Nat)) → Bool
  | [] => true
  | m :: ms =>
    isNodupB (m.map Prod.fst) &&
    m.all (fun (bid, slot) =>
      decide (bid < bands.length) &&
      let b := nthD bands bid ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
      decide (slot < b.free.length) &&
      (nthD b.free slot 999 == i)) &&
    checkMenu1Aux bands (i + 1) ms

theorem checkMenu1Aux_sound {bands : List Band1} {i0 : Nat} {menus : List (List (Nat × Nat))}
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

def checkS1Rows (pins : List (Nat × Nat)) (scale gap : Int) (bands : List Band1)
    (cols : List Int) (frees : List Bool) (i : Nat) :
    List Int → List Int → List Nat → List Nat → List (List (Nat × Nat)) → Bool
  | [], [], [], [], [] => true
  | w :: ws, row :: rows, forbM :: forbMs, domM :: domMs, m :: ms =>
    let (fx, fy) := menuFeeXY bands m
    let ok := match lookupPin pins i with
      | some sp =>
        let sl := row + nthD cols sp 0 + (nthD fx (sp / 7) 0 + nthD fy (sp % 7) 0) -
          scale * (w * radCell sp)
        decide (0 ≤ sl) && (decide (gap < sl) || domM.testBit sp)
      | none =>
        check7RowsR scale w row gap forbM domM 0 fx fy cols frees
    ok && checkS1Rows pins scale gap bands cols frees (i + 1) ws rows forbMs domMs ms
  | _, _, _, _, _ => false

theorem menuFeeAt_le_sumBands {bands : List Band1} {m : List (Nat × Nat)} {i s : Nat}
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

theorem checkS1Rows_sound {pins : List (Nat × Nat)} {scale gap : Int} {bands : List Band1}
    {cols : List Int} {frees : List Bool} {i0 : Nat}
    {ws rows : List Int} {forbMs domMs : List Nat} {menus : List (List (Nat × Nat))}
    (h : checkS1Rows pins scale gap bands cols frees i0 ws rows forbMs domMs menus = true)
    (hmn : checkMenu1Aux bands i0 menus = true)
    (hrx9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 7)
    (hry9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 7)
    (hbL : ∀ b, b ∈ bands → b.rX.length = b.free.length ∧ b.rY.length = b.free.length)
    (q : Bij49) (ob : ObeysPins pins q.f)
    (hpins_lt : ∀ p, p ∈ pins → p.1 < 49)
    (hfrees : frees = buildFreeCells pins)
    (hforb : ∀ k, k < forbMs.length → (nthD forbMs k 0).testBit (q.f (i0 + k)) = false)
    (hlt : i0 + ws.length ≤ 49)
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
        have hi0_lt : i0 < 49 := by simp at hlt; omega
        have hqi_lt : q.f i0 < 49 := q.flt i0 hi0_lt
        let rr := q.f i0 / 7; let cc := q.f i0 % 7
        have hrr : rr < 7 := by omega
        have hcc : cc < 7 := Nat.mod_lt _ (by decide)
        have hrc : 7 * rr + cc = q.f i0 := by omega
        have hfr : nthD frees (7 * rr + cc) false = true := by
          rw [hrc, hfrees]
          exact buildFreeCells_eq ob i0 hi0_lt hqi_lt (fun a b ha hb he => by
            have := congrArg q.inv he; rwa [q.li a ha, q.li b hb] at this) hpins_lt hlp
        have hfb : forbM.testBit (7 * (0 + rr) + cc) = false := by
          rw [Nat.zero_add, hrc]
          simpa [Nat.add_zero, nthD] using hforb 0 (Nat.succ_pos _)
        have hres := check7RowsR_sound h.1 hfy_len (by omega) hcc hfr hfb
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

def checkS1 (pins : List (Nat × Nat)) (scale gap : Int)
    (rows cols : List Int) (forbMs domMs : List Nat)
    (bands : List Band1) (menus : List (List (Nat × Nat))) : Bool :=
  decide (0 < scale) &&
  (rows.length == 49) && (cols.length == 49) &&
  (forbMs.length == 49) && (domMs.length == 49) && (menus.length == 49) &&
  pins.all (fun p => decide (p.1 < 49)) &&
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify pins scale) &&
  checkMenu1Aux bands 0 menus &&
  checkS1Rows pins scale gap bands cols (buildFreeCells pins) 0 W7 rows forbMs domMs menus

theorem checkS1_sound {pins : List (Nat × Nat)} {scale gap : Int}
    {rows cols : List Int} {forbMs domMs : List Nat}
    {bands : List Band1} {menus : List (List (Nat × Nat))}
    (h : checkS1 pins scale gap rows cols forbMs domMs bands menus = true)
    (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    let total := sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands
    scale * scoreLHS q.f ≤ total ∧
    (∀ i, i < 49 → total - scale * scoreLHS q.f ≤ gap → (nthD domMs i 0).testBit (q.f i) = true) := by
  simp only [checkS1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, hrowsL⟩, hcolsL⟩, hforbL⟩, _⟩, hmenuL⟩, hpinsLt⟩, hndD⟩, hbV⟩, hmn⟩, hs1r⟩
  let dflt : Band1 := ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩
  have hpins_lt : ∀ p, p ∈ pins → p.1 < 49 := fun p hp =>
    of_decide_eq_true (all_mem (p := fun x : Nat × Nat => decide (x.1 < 49)) hpinsLt hp)
  have hrx9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rX → r.length = 7 := by
    intro b hb r hr
    have hv := all_mem hbV hb
    simp only [Band1.verify, Bool.and_eq_true] at hv
    have go : ∀ (m rt bi : Int) (cl : Nat) (rs ps : List (List Int)),
        checkAxisAux m rt bi cl rs ps = true → ∀ x, x ∈ rs → x.length = 7 := by
      intro m rt bi cl rs ps hc x hx
      induction rs generalizing cl ps with
      | nil => cases hx
      | cons a as iha =>
        cases ps with | nil => cases hc | cons p ps' =>
        cases ps' with | nil => cases hc | cons q' qs' =>
        simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at hc
        cases hx with
        | head => exact hc.1.1.1.1.1
        | tail _ ht => exact iha (cl + 6) (q' :: qs') hc.2 ht
    cases hpx : b.pX with
    | nil => simp [checkAxis, hpx] at hv
    | cons p ps => cases p with | nil => simp [checkAxis, hpx] at hv | cons p0 p' =>
      cases p' with | cons _ _ => simp [checkAxis, hpx] at hv | nil =>
        have hax := hv.1.2
        simp only [checkAxis, hpx, Bool.and_eq_true] at hax
        exact go _ _ _ 1 b.rX ([p0] :: ps) hax.2 r hr
  have hry9 : ∀ b, b ∈ bands → ∀ r, r ∈ b.rY → r.length = 7 := by
    intro b hb r hr
    have hv := all_mem hbV hb
    simp only [Band1.verify, Bool.and_eq_true] at hv
    have go : ∀ (m rt bi : Int) (cl : Nat) (rs ps : List (List Int)),
        checkAxisAux m rt bi cl rs ps = true → ∀ x, x ∈ rs → x.length = 7 := by
      intro m rt bi cl rs ps hc x hx
      induction rs generalizing cl ps with
      | nil => cases hx
      | cons a as iha =>
        cases ps with | nil => cases hc | cons p ps' =>
        cases ps' with | nil => cases hc | cons q' qs' =>
        simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at hc
        cases hx with
        | head => exact hc.1.1.1.1.1
        | tail _ ht => exact iha (cl + 6) (q' :: qs') hc.2 ht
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
  have hrow_res : ∀ i, i < 49 →
      let sl := nthD rows i 0 + nthD cols (q.f i) 0 + menuFeeAt bands (nthD menus i []) (q.f i) -
        scale * (nthD W7 i 0 * radCell (q.f i))
      0 ≤ sl ∧ (sl ≤ gap → (nthD domMs i 0).testBit (q.f i) = true) := by
    intro i hi
    have := checkS1Rows_sound hs1r hmn hrx9 hry9 hbL q ob hpins_lt rfl
      (fun k hk => by simp at hk ⊢; exact hforb k (by omega))
      (by simp [W7]) (k := i) (by simp [W7]; exact hi)
    simpa only [Nat.zero_add] using this
  let slFn (i : Nat) : Int :=
    nthD rows i 0 + nthD cols (q.f i) 0 + menuFeeAt bands (nthD menus i []) (q.f i) -
      scale * (nthD W7 i 0 * radCell (q.f i))
  have hsl_nn : ∀ i, i ∈ List.range 49 → 0 ≤ slFn i :=
    fun i hi => (hrow_res i (List.mem_range.mp hi)).1
  have hbv_info : ∀ b, b ∈ bands →
      b.d ≤ 24 ∧ (∀ j s, 0 ≤ b.grantAt j s) ∧ b.free.Nodup ∧
      (∀ x, x ∈ b.free → x < 49) ∧
      b.sumGrants q.f ≤ b.mX + b.mY + scale * penalty7 q.f b.d := by
    intro b hb
    have hv := all_mem hbV hb
    simp only [Band1.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hbX⟩, hbY⟩, hrxL⟩, hryL⟩, haxX⟩, haxY⟩
    obtain ⟨hmany, hd24, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hnnX := checkAxis_rows_nonneg haxX
    have hnnY := checkAxis_rows_nonneg haxY
    have hgnn : ∀ j s, 0 ≤ b.grantAt j s := fun j s => by
      unfold Band1.grantAt; have := hnnX j (s / 7); have := hnnY j (s % 7); omega
    have hbx := checkAxis_bound haxX (b.free.map (fun i => q.f i / 7))
      (by simp [hrxL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; have := q.flt i (hflt i hi); omega)
    have hby := checkAxis_bound haxY (b.free.map (fun i => q.f i % 7))
      (by simp [hryL])
      (by intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; exact Nat.mod_lt _ (by decide))
    have hsumX : sumFN (fun i => coord (q.f i / 7)) (groupList b.d) =
        b.bX + 2 * (sumListNat (b.free.map (fun i => q.f i / 7)) : Int) := by
      have hfz : frozenSumCoord pins b.frozen (fun s => coord (s / 7)) = sumFN (fun i => coord (q.f i / 7)) b.frozen :=
        frozenSumCoord_eq ob b.frozen (fun s => coord (s / 7)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbX]; omega
    have hsumY : sumFN (fun i => coord (q.f i % 7)) (groupList b.d) =
        b.bY + 2 * (sumListNat (b.free.map (fun i => q.f i % 7)) : Int) := by
      have hfz : frozenSumCoord pins b.frozen (fun s => coord (s % 7)) = sumFN (fun i => coord (q.f i % 7)) b.frozen :=
        frozenSumCoord_eq ob b.frozen (fun s => coord (s % 7)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbY]; omega
    refine ⟨hd24, hgnn, hnd, hflt, ?_⟩
    unfold Band1.sumGrants Band1.grantAt
    have hadd := sumFN_add
      (fun j => nthD (nthD b.rX j []) (q.f (nthD b.free j 0) / 7) 0)
      (fun j => nthD (nthD b.rY j []) (q.f (nthD b.free j 0) % 7) 0)
      (List.range b.free.length)
    rw [hadd, ← sumAxisRows_eq_range b.rX b.free (fun i => q.f i / 7) hrxL,
        ← sumAxisRows_eq_range b.rY b.free (fun i => q.f i % 7) hryL]
    simp only [penalty7, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hbx hby
    rw [Int.mul_add, Int.mul_add]
    omega
  -- Sum of menuFeeAt <= sum of Band1.sumGrants
  have hfee_le : sumFN (fun i => menuFeeAt bands (nthD menus i []) (q.f i)) (List.range 49) ≤
      sumFN (fun bid => (nthD bands bid dflt).sumGrants q.f) (List.range bands.length) := by
    have hstep1 : sumFN (fun i => menuFeeAt bands (nthD menus i []) (q.f i)) (List.range 49) ≤
        sumFN (fun i => sumFN (fun bid =>
          let b := nthD bands bid dflt
          sumFN (fun j => if nthD b.free j 0 == i then b.grantAt j (q.f i) else 0)
            (List.range b.free.length)) (List.range bands.length)) (List.range 49) := by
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
        (List.range b.free.length)) (List.range 49) =
      sumFN (fun j => sumFN (fun i => if nthD b.free j 0 == i then b.grantAt j (q.f i) else 0)
        (List.range 49)) (List.range b.free.length) := sumFN_swap _ _ _
    rw [hsw]
    apply sumFN_le_sumFN
    intro j hj
    have hjl := List.mem_range.mp hj
    have hk_lt : nthD b.free j 0 < 49 := hbi.2.2.2.1 _ (mem_nthD b.free j 0 hjl)
    have heq_ite : sumFN (fun i => if nthD b.free j 0 == i then b.grantAt j (q.f i) else 0) (List.range 49) =
        sumFN (fun i => if i == nthD b.free j 0 then b.grantAt j (q.f i) else 0) (List.range 49) := by
      apply sumFN_congr
      intro i _
      by_cases h' : i = nthD b.free j 0
      · subst h'; simp
      · have h1 : (nthD b.free j 0 == i) = false := beq_false_of_ne (Ne.symm h')
        have h2 : (i == nthD b.free j 0) = false := beq_false_of_ne h'
        simp [h1, h2]
    rw [heq_ite, sumFN_ite_eq (nthD b.free j 0) hk_lt]
  -- Sum of Band1.sumGrants <= sumElem margin + scale * sumFN penalty7 (range 25)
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
      sumElem (fun b => b.mX + b.mY) bands + scale * sumFN (penalty7 q.f) (List.range 25) := by
    have h1 := sumFN_le_sumFN (xs := List.range bands.length)
      (f := fun bid => (nthD bands bid dflt).sumGrants q.f)
      (g := fun bid => (nthD bands bid dflt).mX + (nthD bands bid dflt).mY +
        scale * penalty7 q.f (nthD bands bid dflt).d)
      (fun bid hbid => (hbv_info _ (mem_nthD bands bid dflt (List.mem_range.mp hbid))).2.2.2.2)
    rw [sumFN_add, sumFN_mul_left, hsumElem_eq bands (fun b => b.mX + b.mY)] at h1
    have hmap_pen : sumFN (fun bid => penalty7 q.f (nthD bands bid dflt).d) (List.range bands.length) =
        sumFN (penalty7 q.f) (bands.map (·.d)) := by
      have go : ∀ (bs : List Band1),
          sumFN (fun bid => penalty7 q.f (nthD bs bid dflt).d) (List.range bs.length) =
          sumFN (penalty7 q.f) (bs.map (·.d)) := by
        intro bs; induction bs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, sumFN]
          rw [List.range_succ_eq_map, sumFN_cons]
          have hm : ∀ (l : List Nat),
              sumFN (fun bid => penalty7 q.f (nthD (a :: as) bid dflt).d) (l.map (· + 1)) =
              sumFN (fun bid => penalty7 q.f (nthD as bid dflt).d) l := by
            intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
          rw [hm, ih]; rfl
      exact go bands
    rw [hmap_pen] at h1
    have hsub_pen : sumFN (penalty7 q.f) (bands.map (·.d)) ≤ sumFN (penalty7 q.f) (List.range 25) := by
      apply sumFN_sublist_le (isNodupB_sound hndD)
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
        have hd24 := (hbv_info b hb).1
        exact List.mem_range.mpr (by omega)
      · intro d _; exact penalty7_nonneg q.f d
    have hmul_pen := Int.mul_le_mul_of_nonneg_left hsub_pen (Int.le_of_lt hpos)
    omega
  -- Combine row sums
  have hsl_sum : sumFN slFn (List.range 49) =
      (sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands) - scale * scoreLHS q.f -
      ((sumElem (fun b => b.mX + b.mY) bands + scale * sumFN (penalty7 q.f) (List.range 25)) -
        sumFN (fun i => menuFeeAt bands (nthD menus i []) (q.f i)) (List.range 49)) := by
    have hrow_eq : sumFN (fun i => nthD rows i 0) (List.range 49) = sumI rows := by
      rw [sumI_eq_sumFN, hrowsL]
    have hcol_eq : sumFN (fun i => nthD cols (q.f i) 0) (List.range 49) = sumI cols := by
      rw [sumFN_bij (f := fun s => nthD cols s 0) q.flt q.li, sumI_eq_sumFN, hcolsL]
    unfold slFn scoreLHS
    rw [sumFN_sub, sumFN_add, sumFN_add, sumFN_mul_left, hrow_eq, hcol_eq, Int.mul_sub]
    omega
  have hmain_le : sumFN slFn (List.range 49) ≤
      (sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands) - scale * scoreLHS q.f := by
    omega
  have htot_nonneg : 0 ≤ sumFN slFn (List.range 49) := sumFN_nonneg hsl_nn
  refine ⟨by omega, fun i hi hgap => ?_⟩
  have hsl_i : slFn i ≤ sumFN slFn (List.range 49) :=
    sumFN_single_le hsl_nn (List.mem_range.mpr hi)
  have hsl_le : slFn i ≤ gap := by omega
  dsimp only [slFn] at hsl_le
  exact (hrow_res i hi).2 hsl_le

/-! ## Complete `checkS2` and `checkS2_sound` -/

def checkS2DomRow (scale w row : Int) (i : Nat) (cols : List Int) (bands : List BandAny)
    (menu : List Nat) (domRow : List Nat) : Bool :=
  domRow.all fun s =>
    let fee := sumElem (fun bid => (nthD bands bid (BandAny.b0 0 0 0 0 [])).grant i s) menu
    decide (scale * (w * radCell s) ≤ row + nthD cols s 0 + fee)

def checkS2Rows (pins : List (Nat × Nat)) (scale : Int) (bands : List BandAny)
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

theorem checkS2Rows_sound {pins : List (Nat × Nat)} {scale : Int} {bands : List BandAny}
    {cols : List Int} {i0 : Nat} {ws rows : List Int} {menus doms : List (List Nat)}
    (h : checkS2Rows pins scale bands cols i0 ws rows menus doms = true)
    (q : Bij49) (ob : ObeysPins pins q.f)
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

def checkS2 (pins : List (Nat × Nat)) (scale : Int) (rows cols : List Int)
    (domL : List (List Nat)) (bands : List BandAny) (menus : List (List Nat)) : Bool :=
  decide (0 < scale) &&
  (rows.length == 49) && (cols.length == 49) && (domL.length == 49) && (menus.length == 49) &&
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify pins domL scale) &&
  menus.all (fun m => isNodupB m && m.all (fun bid => decide (bid < bands.length))) &&
  checkS2Rows pins scale bands cols 0 W7 rows menus domL

theorem sumFN_eq_sumElem (f : Nat → Int) (xs : List Nat) :
    sumFN f xs = sumElem f xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sumFN, sumElem, ih]

theorem checkS2_sound {pins : List (Nat × Nat)} {scale : Int}
    {rows cols : List Int} {domL : List (List Nat)}
    {bands : List BandAny} {menus : List (List Nat)}
    (h : checkS2 pins scale rows cols domL bands menus = true)
    (q : Bij49) (ob : ObeysPins pins q.f)
    (hdom : ∀ i, i < 49 → q.f i ∈ nthD domL i []) :
    scale * scoreLHS q.f ≤ sumI rows + sumI cols + sumElem BandAny.margin bands := by
  simp only [checkS2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hpos, hrowsL⟩, hcolsL⟩, hdomLL⟩, hmenuL⟩, hndD⟩, hbV⟩, hmV⟩, hs2r⟩
  let dflt : BandAny := BandAny.b0 0 0 0 0 []
  have hfee_le : ∀ i, i < 49 →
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
  have hrows : sumFN (fun i => scale * (nthD W7 i 0 * radCell (q.f i))) (List.range 49) ≤
      sumFN (fun i => nthD rows i 0 + nthD cols (q.f i) 0 +
        sumFN (fun bid => (nthD bands bid dflt).grant i (q.f i)) (List.range bands.length))
        (List.range 49) := by
    apply sumFN_le_sumFN
    intro i hi
    have hil := List.mem_range.mp hi
    have h1 := checkS2Rows_sound hs2r q ob (fun k hk => by simp; exact hdom k (by omega))
      (k := i) (by simp [W7]; exact hil)
    simp only [Nat.zero_add] at h1
    have h2 := hfee_le i hil
    have h1' : scale * (nthD W7 i 0 * radCell (q.f i)) ≤
        nthD rows i 0 + nthD cols (q.f i) 0 +
        sumElem (fun bid => (nthD bands bid dflt).grant i (q.f i)) (nthD menus i []) := h1
    omega
  have hr_eq : sumFN (fun i => nthD rows i 0) (List.range 49) = sumI rows := by
    rw [sumI_eq_sumFN, hrowsL]
  have hc_eq : sumFN (fun s => nthD cols s 0) (List.range 49) = sumI cols := by
    rw [sumI_eq_sumFN, hcolsL]
  have hc_bij : sumFN (fun i => nthD cols (q.f i) 0) (List.range 49) = sumI cols := by
    rw [sumFN_bij (f := fun s => nthD cols s 0) q.flt q.li, hc_eq]
  rw [sumFN_mul_left, sumFN_add, sumFN_add, hr_eq, hc_bij, sumFN_swap] at hrows
  have hbands_le : sumFN (fun bid => sumFN (fun i => (nthD bands bid dflt).grant i (q.f i)) (List.range 49))
      (List.range bands.length) ≤
      sumElem BandAny.margin bands + scale * sumFN (penalty7 q.f) (List.range 25) := by
    have h1 := sumFN_le_sumFN (xs := List.range bands.length)
      (f := fun bid => sumFN (fun i => (nthD bands bid dflt).grant i (q.f i)) (List.range 49))
      (g := fun bid => (nthD bands bid dflt).margin + scale * penalty7 q.f (nthD bands bid dflt).d)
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
    have hmap_pen : sumFN (fun bid => penalty7 q.f (nthD bands bid dflt).d) (List.range bands.length) =
        sumFN (penalty7 q.f) (bands.map (·.d)) := by
      have go : ∀ (bs : List BandAny),
          sumFN (fun bid => penalty7 q.f (nthD bs bid dflt).d) (List.range bs.length) =
          sumFN (penalty7 q.f) (bs.map (·.d)) := by
        intro bs; induction bs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, sumFN]
          rw [List.range_succ_eq_map, sumFN_cons]
          have hm : ∀ (l : List Nat),
              sumFN (fun bid => penalty7 q.f (nthD (a :: as) bid dflt).d) (l.map (· + 1)) =
              sumFN (fun bid => penalty7 q.f (nthD as bid dflt).d) l := by
            intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
          rw [hm, ih]; rfl
      exact go bands
    rw [hmap_pen] at h1
    have hsub_pen : sumFN (penalty7 q.f) (bands.map (·.d)) ≤ sumFN (penalty7 q.f) (List.range 25) := by
      apply sumFN_sublist_le (isNodupB_sound hndD)
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
        have hd24 := (BandAny_verify_sound (all_mem hbV hb) q ob hdom).1
        exact List.mem_range.mpr (by omega)
      · intro d _; exact penalty7_nonneg q.f d
    have hmul_pen := Int.mul_le_mul_of_nonneg_left hsub_pen (Int.le_of_lt hpos)
    omega
  unfold scoreLHS
  rw [Int.mul_sub]
  omega

/-- Check `∀ i < 49, maskOf (domL[i]) = domMs[i]` in O(|domL|). -/
def checkDomMasks (domL : List (List Nat)) (domMs : List Nat) : Bool :=
  match domL, domMs with
  | [], [] => true
  | d :: ds, m :: ms => (maskOf d == m) && checkDomMasks ds ms
  | _, _ => false

theorem checkDomMasks_sound {domL : List (List Nat)} {domMs : List Nat}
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

/-- Direct helper for a pure-S1 kill (`scoreLHS q.f < 4 * (cap + 1)`). -/
theorem kill_by_S1 {pins : List (Nat × Nat)} {scale : Int}
    {rows cols : List Int} {forbMs domMs : List Nat}
    {bands : List Band1} {menus : List (List (Nat × Nat))} {cap : Int}
    (hc : checkS1 pins scale (-1) rows cols forbMs domMs bands menus = true)
    (htot : sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands < scale * (4 * (cap + 1)))
    (hpos : 0 < scale)
    (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (cap + 1) := by
  have h1 := (checkS1_sound hc q ob hforb).1
  by_cases hge : 4 * (cap + 1) ≤ scoreLHS q.f
  · exfalso
    have := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpos)
    omega
  · omega

/-- Direct helper for a Two-Stage S1+S2 kill (`scoreLHS q.f < 4 * (cap + 1)`). -/
theorem kill_by_S1S2 {pins : List (Nat × Nat)} {sc1 sc2 gap1 : Int}
    {rows1 cols1 : List Int} {forbMs domMs : List Nat}
    {bands1 : List Band1} {menus1 : List (List (Nat × Nat))}
    {rows2 cols2 : List Int} {domL : List (List Nat)}
    {bands2 : List BandAny} {menus2 : List (List Nat)} {cap : Int}
    (hc1 : checkS1 pins sc1 gap1 rows1 cols1 forbMs domMs bands1 menus1 = true)
    (hgap1 : sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - sc1 * (4 * (cap + 1)) ≤ gap1)
    (hdm : checkDomMasks domL domMs = true)
    (hdomL : domL.length = 49)
    (hc2 : checkS2 pins sc2 rows2 cols2 domL bands2 menus2 = true)
    (htot2 : sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < sc2 * (4 * (cap + 1)))
    (hpos1 : 0 < sc1) (hpos2 : 0 < sc2)
    (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (cap + 1) := by
  by_cases hge : 4 * (cap + 1) ≤ scoreLHS q.f
  · exfalso
    have hmul1 := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpos1)
    have h1 := checkS1_sound hc1 q ob hforb
    have hdom : ∀ i, i < 49 → q.f i ∈ nthD domL i [] := fun i hi =>
      checkDomMasks_sound hdm i (q.f i) (by omega) (h1.2 i hi (by omega))
    have h2 := checkS2_sound hc2 q ob hdom
    have hmul2 := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpos2)
    omega
  · omega

end Delacorte7


namespace Delacorte7Bridge
open scoped BigOperators
open Finset Delacorte7

private lemma W7_eq (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) =
    nthD W7 i.val 0 := by
  revert i; decide +kernel

private lemma phi7_eq (d : ℕ) (hd : d ∈ Icc 1 24) :
    nthD phi7 d 0 = (d.totient : ℤ) := by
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
    ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), f i.val := by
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
  rw [groupList, hsub 49, sumFN_range_eq_fin, Finset.sum_filter]

private lemma sumFN_penalty7_eq (q : ℕ → ℕ) :
    sumFN (penalty7 q) (List.range 25) =
    ∑ d ∈ Icc 1 24,
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((∑ i ∈ s, coord (q i.val / 7)) ^ 2 + (∑ i ∈ s, coord (q i.val % 7)) ^ 2) := by
  have h0 : List.range 25 = 0 :: (List.range 24).map (· + 1) := by
    rw [List.range_succ_eq_map]
  rw [h0, sumFN_cons]
  have hp0 : penalty7 q 0 = 0 := by simp [penalty7]
  rw [hp0, Int.zero_add]
  have hmap : ∀ (m : ℕ) (h : ℕ → ℤ),
      sumFN h ((List.range m).map (· + 1)) = ∑ d ∈ Icc 1 m, h d := by
    intro m h; induction m with
    | zero => simp [sumFN]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sumFN_append, sumFN, sumFN,
        Int.add_zero, ih]
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
  rw [hmap 24 (penalty7 q)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d ∧ d ≤ 24 := Finset.mem_Icc.mp hd
  have hmany : 1 < 49 / d := by
    have h2 : 2 ≤ 49 / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  simp only [penalty7, if_pos hmany, phi7_eq d hd, sumFN_groupList_eq]
  ring

theorem of_injective_bound (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g)
    (hkill : ∀ q : Bij49, (∀ i : Fin 49, q.f i.val = 7 * (g i).1.val + (g i).2.val) →
      scoreLHS q.f < 4 * (57192 + 1)) :
    let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
    let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
         (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ) := by
  let enc : Fin 49 → Fin 49 := fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩
  have henc_inj : Function.Injective enc := by
    intro a b hab
    have hv : 7 * (g a).1.val + (g a).2.val = 7 * (g b).1.val + (g b).2.val := congrArg Fin.val hab
    have ha2 := (g a).2.isLt; have hb2 := (g b).2.isLt
    exact hinj (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  let qE : Equiv.Perm (Fin 49) := Equiv.ofBijective enc ((Finite.injective_iff_bijective).mp henc_inj)
  let q : Bij49 := {
    f := fun i => if h : i < 49 then (qE ⟨i, h⟩).val else 0
    inv := fun s => if h : s < 49 then (qE.symm ⟨s, h⟩).val else 0
    flt := fun i hi => by simp only [dif_pos hi]; exact (qE ⟨i, hi⟩).isLt
    invlt := fun s hs => by simp only [dif_pos hs]; exact (qE.symm ⟨s, hs⟩).isLt
    li := fun i hi => by
      simp only [dif_pos hi, dif_pos (qE ⟨i, hi⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    ri := fun s hs => by
      simp only [dif_pos hs, dif_pos (qE.symm ⟨s, hs⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
  }
  have hq : ∀ i : Fin 49, q.f i.val = 7 * (g i).1.val + (g i).2.val := by
    intro i; simp only [q, dif_pos i.isLt, Fin.eta]; rfl
  have hlt := hkill q hq
  have hx : ∀ i : Fin 49, 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1) = coord (q.f i.val / 7) := by
    intro i; unfold coord; have h1 := hq i; have h2 := (g i).2.isLt
    have hdiv : q.f i.val / 7 = (g i).1.val := by omega
    rw [hdiv]; ring
  have hy : ∀ i : Fin 49, 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1) = coord (q.f i.val % 7) := by
    intro i; unfold coord; have h1 := hq i; have h2 := (g i).2.isLt
    have hmod : q.f i.val % 7 = (g i).2.val := by omega
    rw [hmod]; ring
  have hrad : ∀ i : Fin 49, coord (q.f i.val / 7) ^ 2 + coord (q.f i.val % 7) ^ 2 = radCell (q.f i.val) := by
    intro i; unfold radCell; ring
  have heq :
      (∑ d ∈ Icc 1 (49 / 2),
        let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
          (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
          (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
          (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) = scoreLHS q.f := by
    change (∑ d ∈ Icc 1 24, _) = scoreLHS q.f
    have hstep : ∀ d ∈ Icc 1 24,
        (d.totient : ℤ) * (((univ.filter (fun i : Fin 49 => d ∣ i.val + 1)).card : ℤ) *
          (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1),
            ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
          (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
          (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2) =
        (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (q.f i.val)) -
        (d.totient : ℤ) * ((∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), coord (q.f i.val / 7)) ^ 2 +
          (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), coord (q.f i.val % 7)) ^ 2) := by
      intro d _
      simp only [hx, hy, hrad]
      have hsum : (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (q.f i.val)) =
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) *
          (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), radCell (q.f i.val)) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      rw [hsum]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← sumFN_penalty7_eq q.f]
    unfold scoreLHS
    rw [sumFN_range_eq_fin]
    congr 1
    calc
      (∑ d ∈ Icc 1 24, ∑ i : Fin 49,
          (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
            (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
            radCell (q.f i.val))
          = ∑ i : Fin 49, ∑ d ∈ Icc 1 24,
              (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
                (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
                radCell (q.f i.val) := Finset.sum_comm
      _ = ∑ i : Fin 49, nthD W7 i.val 0 * radCell (q.f i.val) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, W7_eq i]
  -- Divisibility by 4: every coord is even, so scoreLHS q.f is a multiple of 4
  have h4 : 4 ∣ scoreLHS q.f := by
    rw [← heq]
    refine Finset.dvd_sum fun d _ => dvd_mul_of_dvd_right ?_ _
    have hdiv_sq : ∀ (f : Fin 49 → ℤ), (∀ i, 2 ∣ f i) → ∀ s : Finset (Fin 49), 4 ∣ (∑ i ∈ s, f i) ^ 2 := by
      intro f hf s
      obtain ⟨k, hk⟩ : 2 ∣ ∑ i ∈ s, f i := Finset.dvd_sum fun i _ => hf i
      rw [hk]; exact ⟨k * k, by ring⟩
    have hxe : ∀ i : Fin 49, 2 ∣ (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) := fun i => ⟨(g i).1.val - 3, by ring⟩
    have hye : ∀ i : Fin 49, 2 ∣ (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) := fun i => ⟨(g i).2.val - 3, by ring⟩
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right ?_ _) (hdiv_sq _ hxe _)) (hdiv_sq _ hye _)
    refine Finset.dvd_sum fun i _ => dvd_add ?_ ?_
    · obtain ⟨k, hk⟩ := hxe i; rw [hk]; exact ⟨k * k, by ring⟩
    · obtain ⟨k, hk⟩ := hye i; rw [hk]; exact ⟨k * k, by ring⟩
  dsimp only
  rw [heq]
  obtain ⟨m, hm⟩ := h4
  omega

end Delacorte7Bridge

namespace C_rest15
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(5,4),(11,35),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(32,3),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,123145302310912,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rows1 : List Int := [0,192,(-700),177,(-440),4840,(-63),912,285,420,349,8372,(-418),298,(-328),1533,(-736),8476,(-525),8580,7644,5320,62,14472,(-438),743,(-539),6280,0,10244,0,(-2776),4356,595,(-114),14616,0,679,(-434),9828,0,14760,0,8164,8892,909,0,16200,(-58)]
private def cols1 : List Int := [0,0,0,0,0,0,0,0,2657,1407,1053,1393,2650,0,0,1407,392,196,392,1396,3619,3119,1042,196,0,196,1040,3113,3642,1407,395,196,393,1396,3620,0,2661,1407,1075,1396,2656,0,0,0,3604,3122,3589,0,0]
private def b1_0 : Band1 := { d := 3, rate := 2, bX := (-46), bY := (-34), free := [2,8,14,26,38], frozen := [47,23,35,41,11,17,44,29,20,32,5], rX := [[0,486,500,498,496,465,37],[0,486,431,476,452,450,436],[0,14,499,513,736,734,306],[0,486,432,470,384,444,436],[37,87,31,71,0,45,37]], rY := [[0,457,458,457,460,459,6],[0,75,35,77,48,79,78],[0,148,148,149,148,151,106],[0,75,35,75,28,77,78],[16,8,0,18,3,2,10]], pX := [[0],[0,486,500,498,496,465,37],[0,486,972,986,984,982,974,972,948,946,932,901,473],[0,486,972,986,1471,1485,1708,1722,1720,1718,1716,1708,1706,1682,1680,1666,1635,1207,779],[0,486,972,1458,1472,1957,1971,2194,2208,2206,2204,2202,2194,2192,2178,2176,2152,2150,2142,2124,2116,2102,2071,1643,1215],[37,523,1009,1495,1545,1994,2044,2231,2281,2295,2293,2291,2289,2281,2279,2265,2263,2249,2247,2229,2221,2213,2195,2187,2179,2161,2153,2139,2108,1680,1252]], pY := [[0],[0,457,458,457,460,459,6],[0,457,532,533,534,535,536,537,536,539,538,537,84],[0,457,605,680,681,682,683,684,685,685,687,687,688,687,690,689,688,643,190],[0,457,605,680,755,756,757,758,759,760,760,762,762,763,763,765,765,765,766,767,768,767,766,721,268],[16,473,621,696,771,772,773,774,775,776,776,778,778,779,780,781,781,781,783,783,784,784,785,786,785,784,778,777,776,731,278]], mX := 2187, mY := 781 }
private def b1_1 : Band1 := { d := 4, rate := 2, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[0,196,219,197,220,197,70],[0,196,204,227,220,221,244],[0,23,219,212,220,114,251],[57,0,81,56,81,89,113]], rY := [[0,137,161,128,177,168,11],[0,24,48,72,96,87,111],[0,76,206,156,254,278,318],[55,0,261,211,309,203,373]], pX := [[0],[0,196,219,197,220,197,70],[0,196,392,415,423,446,439,447,463,441,464,441,314],[0,196,392,415,611,634,642,665,658,666,682,697,690,698,714,692,715,692,565],[57,253,449,472,668,691,699,722,723,746,739,754,763,778,771,779,795,810,803,811,827,805,828,805,678]], pY := [[0],[0,137,161,128,177,168,11],[0,137,161,185,209,233,257,249,273,264,288,279,122],[0,137,213,343,367,391,415,455,479,503,527,551,575,567,591,582,606,597,440],[55,192,268,398,474,604,628,652,676,716,740,764,788,828,852,876,900,924,948,940,964,955,979,970,813]], mX := 771, mY := 756 }
private def b1_2 : Band1 := { d := 5, rate := 4, bX := (-38), bY := (-30), free := [4,9,14,24,34], frozen := [44,19,29,39], rX := [[120,369,367,382,366,367,0],[0,249,247,496,521,505,520],[0,249,246,495,521,546,180],[0,368,365,381,365,366,0],[0,16,32,47,31,46,44]], rY := [[0,377,367,378,378,379,6],[402,402,380,292,204,88,0],[527,528,186,0,197,530,442],[0,377,365,378,378,379,5],[34,34,46,35,47,0,31]], pX := [[0],[120,369,367,382,366,367,0],[120,369,618,616,865,890,888,903,887,902,886,887,520],[120,369,618,867,865,1114,1139,1360,1386,1411,1436,1434,1449,1433,1448,1432,1433,1067,700],[120,488,737,986,1235,1233,1482,1507,1728,1754,1779,1804,1802,1817,1815,1830,1814,1829,1813,1814,1798,1799,1433,1067,700],[120,488,737,986,1235,1251,1482,1507,1728,1754,1779,1804,1820,1836,1851,1849,1864,1862,1877,1861,1876,1874,1875,1873,1860,1858,1845,1843,1477,1111,744]], pY := [[0],[0,377,367,378,378,379,6],[402,779,779,780,780,781,781,759,671,583,467,379,6],[929,1306,1307,1307,1308,1308,1309,1309,1310,1310,1311,1311,1289,1201,1113,1025,909,821,448],[929,1306,1683,1684,1684,1685,1685,1686,1686,1687,1687,1688,1688,1689,1689,1690,1690,1668,1580,1492,1404,1288,1200,827,453],[963,1340,1717,1718,1729,1730,1730,1731,1731,1732,1732,1733,1733,1734,1734,1735,1735,1736,1736,1737,1737,1721,1721,1699,1611,1523,1435,1319,1231,858,484]], mX := 1861, mY := 1735 }
private def b1_3 : Band1 := { d := 6, rate := 2, bX := 0, bY := (-2), free := [], frozen := [47,23,35,41,11,17,29,5], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-8) }
private def b1_4 : Band1 := { d := 7, rate := 6, bX := (-30), bY := (-28), free := [6,13,34,48], frozen := [41,20,27], rX := [[0,221,219,221,219,220,0],[4,5,221,219,221,0,1],[0,1472,1473,1472,1473,1437,1473],[0,216,215,216,215,216,0]], rY := [[0,257,256,245,269,268,5],[0,372,629,795,1052,1140,1164],[16,0,29,13,42,41,40],[0,257,256,245,269,268,52]], pX := [[0],[0,221,219,221,219,220,0],[4,225,226,442,440,442,440,442,440,441,221,221,1],[4,1476,1697,1698,1914,1915,1914,1915,1914,1915,1914,1915,1913,1915,1913,1914,1694,1694,1474],[4,1476,1697,1913,1914,2130,2131,2130,2131,2130,2131,2130,2131,2130,2131,2130,2131,2130,2131,2129,2130,1914,1910,1694,1474]], pY := [[0],[0,257,256,245,269,268,5],[0,372,629,886,1052,1309,1397,1421,1420,1409,1433,1432,1169],[16,388,645,902,1068,1325,1413,1437,1436,1450,1449,1463,1462,1461,1475,1474,1473,1472,1209],[16,388,645,902,1159,1325,1582,1670,1694,1693,1707,1706,1720,1719,1718,1732,1731,1730,1744,1743,1742,1741,1740,1524,1261]], mX := 2130, mY := 1718 }
private def b1_5 : Band1 := { d := 8, rate := 4, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[0,31,0,31,0,4,0],[32,28,32,0,32,0,32],[0,4439,4428,4412,4428,4412,4428]], rY := [[68,52,36,10,4,0,0],[68,64,48,32,16,0,16],[68,64,48,32,16,0,16]], pX := [[0],[0,31,0,31,0,4,0],[32,63,59,63,59,63,32,63,32,63,32,36,32],[32,4471,4502,4498,4502,4498,4502,4491,4502,4491,4502,4491,4475,4491,4475,4491,4460,4464,4460]], pY := [[0],[68,52,36,10,4,0,0],[136,132,116,100,84,68,84,68,52,32,20,16,16],[204,200,196,180,164,148,152,148,132,116,100,84,100,84,68,48,36,32,32]], mX := 4475, mY := 84 }
private def b1_6 : Band1 := { d := 9, rate := 6, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[96,24,0,17,29,53,77],[0,849,825,849,873,885,902]], rY := [[100,28,4,0,6,30,28],[98,26,2,0,24,30,26]], pX := [[0],[96,24,0,17,29,53,77],[96,945,921,945,969,981,998,926,902,926,950,962,979]], pY := [[0],[100,28,4,0,6,30,28],[198,126,102,100,124,130,126,54,30,54,60,58,54]], mX := 902, mY := 30 }
private def b1_7 : Band1 := { d := 10, rate := 4, bX := (-10), bY := 0, free := [9], frozen := [19,29,39], rX := [[400,256,144,64,16,0,16]], rY := [[0,16,64,144,256,400,576]], pX := [[0],[400,256,144,64,16,0,16]], pY := [[0],[0,16,64,144,256,400,576]], mX := 0, mY := 0 }
private def b1_8 : Band1 := { d := 11, rate := 10, bX := (-10), bY := (-6), free := [10], frozen := [43,21,32], rX := [[1000,640,360,160,40,0,40]], rY := [[360,160,40,0,40,160,360]], pX := [[0],[1000,640,360,160,40,0,40]], pY := [[0],[360,160,40,0,40,160,360]], mX := 0, mY := 0 }
private def b1_9 : Band1 := { d := 12, rate := 4, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-16), mY := 0 }
private def b1_10 : Band1 := { d := 13, rate := 12, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[337,369,334,360,334,367,0],[3,35,0,26,0,33,31],[0,1408,1438,1436,1469,1443,1469]], rY := [[0,377,372,356,372,389,6],[37,53,0,32,13,64,48],[4,21,4,0,16,32,16]], pX := [[0],[337,369,334,360,334,367,0],[340,372,404,369,395,370,402,400,393,391,400,398,31],[340,1748,1780,1812,1842,1841,1873,1847,1873,1839,1871,1869,1871,1869,1869,1867,1869,1867,1500]], pY := [[0],[0,377,372,356,372,389,6],[37,414,430,425,409,426,442,436,421,436,453,437,54],[41,418,435,451,446,430,447,463,457,442,458,474,468,453,469,485,469,453,70]], mX := 1839, mY := 442 }
private def b1_11 : Band1 := { d := 14, rate := 6, bX := (-6), bY := (-14), free := [13], frozen := [41,27], rX := [[216,96,24,0,24,96,216]], rY := [[1152,840,576,360,192,72,0]], pX := [[0],[216,96,24,0,24,96,216]], pY := [[0],[1152,840,576,360,192,72,0]], mX := 0, mY := (-24) }
private def b1_12 : Band1 := { d := 15, rate := 8, bX := (-14), bY := (-6), free := [14], frozen := [44,29], rX := [[1536,1120,768,480,256,96,0]], rY := [[288,128,32,0,32,128,288]], pX := [[0],[1536,1120,768,480,256,96,0]], pY := [[0],[288,128,32,0,32,128,288]], mX := (-32), mY := 0 }
private def b1_13 : Band1 := { d := 16, rate := 8, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[3,131,35,0,34,66,98],[95,128,32,0,32,64,95]], rY := [[288,128,32,0,32,1,33],[288,128,32,0,32,1,33]], pX := [[0],[3,131,35,0,34,66,98],[98,226,259,163,131,163,195,226,130,98,130,162,193]], pY := [[0],[288,128,32,0,32,1,33],[576,416,320,288,320,289,321,161,65,33,65,34,66]], mX := 98, mY := 33 }
private def b1_14 : Band1 := { d := 17, rate := 16, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[385,449,492,533,492,449,0],[148,84,41,0,41,84,148]], rY := [[0,457,500,530,514,468,6],[66,62,16,0,30,73,78]], pX := [[0],[385,449,492,533,492,449,0],[533,597,640,681,640,597,533,597,640,681,640,597,148]], pY := [[0],[0,457,500,530,514,468,6],[66,523,566,596,592,576,530,573,603,608,592,546,84]], mX := 533, mY := 530 }
private def b1_15 : Band1 := { d := 18, rate := 6, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-24) }
private def b1_16 : Band1 := { d := 19, rate := 18, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[297,369,425,466,425,369,0],[169,97,41,0,41,97,169]], rY := [[0,393,449,463,463,408,6],[127,55,0,0,14,70,142]], pX := [[0],[297,369,425,466,425,369,0],[466,538,594,635,594,538,466,538,594,635,594,538,169]], pY := [[0],[0,393,449,463,463,408,6],[127,520,576,590,590,535,463,535,591,605,605,550,148]], mX := 466, mY := 463 }
private def b1_17 : Band1 := { d := 21, rate := 12, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-48) }
private def b1_18 : Band1 := { d := 22, rate := 10, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-40), mY := 0 }
private def b1_19 : Band1 := { d := 23, rate := 22, bX := (-12), bY := (-12), free := [22,45], frozen := [], rX := [[0,88,176,167,174,86,174],[2,90,2,9,0,88,176]], rY := [[0,217,305,307,317,229,6],[176,88,0,10,12,100,188]], pX := [[0],[0,88,176,167,174,86,174],[2,90,178,266,257,264,176,264,352,343,350,262,350]], pY := [[0],[0,217,305,307,317,229,6],[176,393,481,483,493,405,317,405,493,495,505,417,194]], mX := 176, mY := 317 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18,b1_19]
private def menus1 : List (List (Nat × Nat)) := [[],[],[(0,0)],[(1,0)],[(2,0)],[],[(4,0)],[(1,1),(5,0)],[(0,1),(6,0)],[(2,1),(7,0)],[(8,0)],[],[(10,0)],[(4,1),(11,0)],[(0,2),(2,2),(12,0)],[(1,2),(5,1),(13,0)],[(14,0)],[],[(16,0)],[],[],[],[(19,0)],[],[(2,3)],[(10,1)],[(0,3),(6,1)],[],[],[],[],[(1,3),(5,2),(13,1)],[],[(14,1)],[(2,4),(4,2)],[],[],[(16,1)],[(0,4),(10,2)],[],[],[],[],[],[],[(19,1)],[],[],[(4,3)]]
private def domMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 1 (-1) rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_tot : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 < 1 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1 ok_s1 (of_decide_eq_true ok_tot) (by decide) q ob hforb
end C_rest15

namespace C_45_ne11
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(5,4),(11,35),(14,45),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(32,3),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,274877906944,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rows1 : List Int := [0,176,(-975),(-17),(-1931),4840,(-881),700,323,(-1222),313,8372,(-675),364,5076,1084,(-1026),8476,(-794),8580,7644,5320,(-331),14472,(-1931),600,(-446),6280,0,10244,0,(-987),4356,481,(-2481),14616,0,619,(-568),9828,0,14760,0,8164,8892,731,0,16200,(-355)]
private def cols1 : List Int := [0,0,0,0,0,0,0,0,2636,1405,1040,1396,2641,0,0,1421,392,196,392,1403,3699,3131,1044,196,0,196,1054,3203,3641,1427,392,196,397,1414,3714,0,2667,1427,1053,1427,2672,0,0,0,3664,0,3689,0,0]
private def b1_0 : Band1 := { d := 2, rate := 1, bX := (-70), bY := (-70), free := [1,3,7,9,13,15,25,31,33,37,45], frozen := [47,23,35,41,11,17,19,29,39,27,43,21,5], rX := [[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0],[12,10,8,6,4,2,0]], rY := [[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0],[24,20,16,12,8,4,0]], pX := [[0],[12,10,8,6,4,2,0],[24,22,20,18,16,14,12,10,8,6,4,2,0],[36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[72,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[84,82,80,78,76,74,72,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[96,94,92,90,88,86,84,82,80,78,76,74,72,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[108,106,104,102,100,98,96,94,92,90,88,86,84,82,80,78,76,74,72,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[120,118,116,114,112,110,108,106,104,102,100,98,96,94,92,90,88,86,84,82,80,78,76,74,72,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[132,130,128,126,124,122,120,118,116,114,112,110,108,106,104,102,100,98,96,94,92,90,88,86,84,82,80,78,76,74,72,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0]], pY := [[0],[24,20,16,12,8,4,0],[48,44,40,36,32,28,24,20,16,12,8,4,0],[72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[120,116,112,108,104,100,96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[144,140,136,132,128,124,120,116,112,108,104,100,96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[168,164,160,156,152,148,144,140,136,132,128,124,120,116,112,108,104,100,96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[192,188,184,180,176,172,168,164,160,156,152,148,144,140,136,132,128,124,120,116,112,108,104,100,96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[216,212,208,204,200,196,192,188,184,180,176,172,168,164,160,156,152,148,144,140,136,132,128,124,120,116,112,108,104,100,96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[240,236,232,228,224,220,216,212,208,204,200,196,192,188,184,180,176,172,168,164,160,156,152,148,144,140,136,132,128,124,120,116,112,108,104,100,96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0],[264,260,256,252,248,244,240,236,232,228,224,220,216,212,208,204,200,196,192,188,184,180,176,172,168,164,160,156,152,148,144,140,136,132,128,124,120,116,112,108,104,100,96,92,88,84,80,76,72,68,64,60,56,52,48,44,40,36,32,28,24,20,16,12,8,4,0]], mX := 62, mY := 124 }
private def b1_1 : Band1 := { d := 3, rate := 2, bX := (-34), bY := (-28), free := [2,8,26,38], frozen := [47,23,35,41,11,17,44,29,20,32,5,14], rX := [[332,685,684,688,680,672,0],[0,353,313,337,302,321,313],[0,353,313,337,302,321,313],[88,67,6,64,0,48,40]], rY := [[72,539,551,546,547,529,0],[85,114,91,0,66,61,61],[85,114,91,0,66,61,61],[236,201,196,0,188,183,160]], pX := [[0],[332,685,684,688,680,672,0],[332,685,1038,1037,1041,1033,1025,1017,1009,1001,993,985,313],[332,685,1038,1391,1390,1394,1386,1378,1370,1362,1354,1346,1338,1330,1322,1314,1306,1298,626],[420,773,1126,1479,1478,1482,1474,1466,1458,1450,1442,1434,1426,1418,1410,1402,1394,1386,1378,1370,1362,1354,1346,1338,666]], pY := [[0],[72,539,551,546,547,529,0],[157,624,653,665,660,661,643,620,613,608,608,590,61],[242,709,738,767,779,774,775,757,734,727,722,722,704,681,674,669,669,651,122],[478,945,974,1003,1015,1010,1011,993,971,963,963,958,940,918,910,910,905,887,865,857,857,852,834,811,282]], mX := 1386, mY := 910 }
private def b1_2 : Band1 := { d := 4, rate := 2, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[188,307,313,304,311,294,0],[0,119,119,126,118,124,124],[0,6,125,91,123,61,130],[112,0,119,85,117,69,124]], rY := [[44,196,220,211,242,232,0],[224,248,272,0,294,325,308],[508,537,670,0,718,742,782],[508,505,670,0,718,742,782]], pX := [[0],[188,307,313,304,311,294,0],[188,307,426,432,433,439,431,437,437,435,435,418,124],[188,307,426,432,551,557,558,564,556,562,563,569,561,567,567,565,565,548,254],[300,419,538,544,663,669,670,676,677,683,675,681,682,688,680,686,687,693,685,691,691,689,689,672,378]], pY := [[0],[44,196,220,211,242,232,0],[268,420,444,468,492,490,521,545,536,567,557,540,308],[776,928,957,1090,1114,1138,1162,1202,1226,1250,1274,1272,1303,1327,1318,1349,1339,1322,1090],[1284,1436,1465,1598,1627,1760,1784,1808,1832,1872,1896,1920,1944,1984,2008,2032,2056,2054,2085,2109,2100,2131,2121,2104,1872]], mX := 680, mY := 1912 }
private def b1_3 : Band1 := { d := 5, rate := 4, bX := (-26), bY := (-24), free := [4,9,24,34], frozen := [44,19,29,39,14], rX := [[0,1780,1779,1788,1772,1767,1220],[0,1780,1779,1976,2016,2014,1998],[0,1780,1780,1789,1769,1768,1221],[0,48,32,30,40,39,48]], rY := [[72,464,447,471,455,449,0],[522,504,466,0,258,134,20],[72,459,451,471,455,449,0],[465,447,431,0,409,403,387]], pX := [[0],[0,1780,1779,1788,1772,1767,1220],[0,1780,3560,3559,3756,3796,3795,3804,3802,3786,3781,3765,3218],[0,1780,3560,5340,5340,5536,5576,5576,5585,5584,5593,5591,5575,5570,5554,5549,5533,4986,4439],[0,1780,3560,5340,5388,5536,5584,5624,5624,5633,5632,5641,5639,5624,5633,5632,5641,5639,5623,5618,5602,5597,5581,5034,4487]], pY := [[0],[72,464,447,471,455,449,0],[594,986,969,993,977,971,953,915,713,707,583,469,20],[666,1058,1445,1437,1457,1444,1464,1448,1442,1426,1420,1402,1364,1162,1156,1032,918,469,20],[1131,1523,1910,1902,1922,1909,1929,1913,1907,1891,1885,1867,1851,1845,1829,1823,1807,1789,1751,1559,1543,1419,1305,856,407]], mX := 5624, mY := 1851 }
private def b1_4 : Band1 := { d := 6, rate := 2, bX := 0, bY := (-2), free := [], frozen := [47,23,35,41,11,17,29,5], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-8) }
private def b1_5 : Band1 := { d := 7, rate := 6, bX := (-30), bY := (-28), free := [6,13,34,48], frozen := [41,20,27], rX := [[0,966,956,955,945,944,527],[24,23,170,160,159,1,0],[0,3414,3413,3403,3391,3392,3391],[355,439,429,428,418,417,0]], rY := [[72,339,330,341,340,343,0],[0,267,534,243,854,1048,1059],[25,0,27,30,24,39,31],[72,339,331,341,340,343,0]], pX := [[0],[0,966,956,955,945,944,527],[24,990,989,1136,1126,1125,1115,1114,1104,1103,945,944,527],[24,3438,4404,4403,4550,4549,4539,4538,4528,4527,4517,4516,4506,4505,4495,4494,4336,4335,3918],[379,3793,4759,4843,4905,4989,4988,4978,4977,4967,4966,4956,4955,4945,4944,4934,4933,4923,4922,4912,4911,4753,4752,4335,3918]], pY := [[0],[72,339,330,341,340,343,0],[72,339,606,873,926,1193,1387,1398,1389,1400,1399,1402,1059],[97,364,631,898,951,1218,1412,1423,1414,1425,1428,1427,1437,1429,1439,1438,1441,1433,1090],[169,436,703,970,1237,1290,1557,1751,1762,1754,1764,1767,1766,1776,1768,1778,1777,1780,1779,1782,1781,1784,1776,1433,1090]], mX := 4934, mY := 1768 }
private def b1_6 : Band1 := { d := 8, rate := 4, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[0,27,11,18,2,0,2],[0,27,25,9,16,0,16],[16,27,25,9,16,0,16]], rY := [[128,112,64,48,32,48,0],[80,64,80,32,16,0,16],[80,96,80,32,16,0,16]], pX := [[0],[0,27,11,18,2,0,2],[0,27,54,52,45,43,27,43,27,34,18,16,18],[16,43,70,81,79,77,70,68,70,68,61,59,43,59,43,50,34,32,34]], pY := [[0],[128,112,64,48,32,48,0],[208,192,208,192,144,128,144,128,80,64,48,64,16],[288,304,288,304,288,272,224,240,224,208,160,144,160,144,96,80,64,80,32]], mX := 43, mY := 144 }
private def b1_7 : Band1 := { d := 9, rate := 6, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[150,78,24,0,24,79,25],[0,847,793,769,793,848,794]], rY := [[120,48,24,0,24,96,72],[120,48,24,0,24,96,72]], pX := [[0],[150,78,24,0,24,79,25],[150,997,943,919,943,998,944,872,848,872,927,873,819]], pY := [[0],[120,48,24,0,24,96,72],[240,168,144,120,144,216,192,120,96,120,192,168,144]], mX := 848, mY := 96 }
private def b1_8 : Band1 := { d := 10, rate := 4, bX := (-10), bY := 0, free := [9], frozen := [19,29,39], rX := [[400,256,144,64,16,0,16]], rY := [[0,16,64,144,256,400,576]], pX := [[0],[400,256,144,64,16,0,16]], pY := [[0],[0,16,64,144,256,400,576]], mX := 0, mY := 0 }
private def b1_9 : Band1 := { d := 11, rate := 10, bX := (-10), bY := (-6), free := [10], frozen := [43,21,32], rX := [[1000,640,360,160,40,0,40]], rY := [[360,160,40,0,40,160,360]], pX := [[0],[1000,640,360,160,40,0,40]], pY := [[0],[360,160,40,0,40,160,360]], mX := 0, mY := 0 }
private def b1_10 : Band1 := { d := 12, rate := 4, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-16), mY := 0 }
private def b1_11 : Band1 := { d := 13, rate := 12, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[570,592,562,532,557,579,0],[0,92,24,32,54,79,0],[0,1353,1323,1293,1315,1340,1311]], rY := [[72,459,411,403,401,449,0],[132,130,82,0,76,143,87],[57,56,39,0,21,69,61]], pX := [[0],[570,592,562,532,557,579,0],[570,662,684,654,624,649,671,641,611,636,658,579,0],[570,1923,2015,2037,2007,1977,2002,2024,1995,1965,1989,2011,1982,1952,1976,1998,1969,1890,1311]], pY := [[0],[72,459,411,403,401,449,0],[204,591,589,541,533,581,602,554,546,544,592,536,87],[261,648,647,645,628,638,660,658,650,602,650,671,663,615,613,661,653,597,148]], mX := 1965, mY := 602 }
private def b1_12 : Band1 := { d := 14, rate := 6, bX := (-6), bY := (-14), free := [13], frozen := [41,27], rX := [[216,96,24,0,24,96,216]], rY := [[1152,840,576,360,192,72,0]], pX := [[0],[216,96,24,0,24,96,216]], pY := [[0],[1152,840,576,360,192,72,0]], mX := 0, mY := (-24) }
private def b1_13 : Band1 := { d := 15, rate := 8, bX := (-2), bY := 0, free := [], frozen := [44,29,14], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-32), mY := 0 }
private def b1_14 : Band1 := { d := 16, rate := 8, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[288,128,32,0,32,77,109],[0,2205,2109,2077,2109,2141,2186]], rY := [[288,128,32,0,32,0,32],[288,128,32,0,32,0,32]], pX := [[0],[288,128,32,0,32,77,109],[288,2493,2397,2365,2397,2429,2474,2314,2218,2186,2218,2263,2295]], pY := [[0],[288,128,32,0,32,0,32],[576,416,320,288,320,288,320,160,64,32,64,32,64]], mX := 2186, mY := 32 }
private def b1_15 : Band1 := { d := 17, rate := 16, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[702,638,687,740,681,617,0],[0,156,92,33,86,135,0]], rY := [[72,539,603,653,612,557,0],[105,96,41,0,50,114,60]], pX := [[0],[702,638,687,740,681,617,0],[702,858,794,843,896,837,773,826,875,816,752,617,0]], pY := [[0],[72,539,603,653,612,557,0],[177,644,708,758,749,708,653,717,767,726,672,617,60]], mX := 773, mY := 653 }
private def b1_16 : Band1 := { d := 18, rate := 6, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-24) }
private def b1_17 : Band1 := { d := 19, rate := 18, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[613,558,615,652,609,537,0],[39,115,43,0,37,94,39]], rY := [[72,459,531,565,540,477,0],[145,88,25,0,34,106,178]], pX := [[0],[613,558,615,652,609,537,0],[652,728,673,730,767,724,652,709,746,703,648,576,39]], pY := [[0],[72,459,531,565,540,477,0],[217,604,676,710,685,628,565,637,709,743,718,655,178]], mX := 652, mY := 565 }
private def b1_18 : Band1 := { d := 21, rate := 12, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-48) }
private def b1_19 : Band1 := { d := 22, rate := 10, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-40), mY := 0 }
private def b1_20 : Band1 := { d := 23, rate := 22, bX := (-12), bY := (-12), free := [22,45], frozen := [], rX := [[369,399,476,476,465,377,0],[107,99,11,0,0,77,107]], rY := [[72,299,387,389,396,312,0],[321,248,164,0,173,261,349]], pX := [[0],[369,399,476,476,465,377,0],[476,506,583,583,575,564,476,553,583,583,572,484,107]], pY := [[0],[72,299,387,389,396,312,0],[393,620,708,710,717,644,560,648,736,738,745,661,349]], mX := 476, mY := 560 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18,b1_19,b1_20]
private def menus1 : List (List (Nat × Nat)) := [[],[(0,0)],[(1,0)],[(0,1),(2,0)],[(3,0)],[],[(5,0)],[(0,2),(2,1),(6,0)],[(1,1),(7,0)],[(0,3),(3,1),(8,0)],[(9,0)],[],[(11,0)],[(0,4),(5,1),(12,0)],[],[(0,5),(2,2),(6,1),(14,0)],[(15,0)],[],[(17,0)],[],[],[],[(20,0)],[],[(3,2)],[(0,6),(11,1)],[(1,2),(7,1)],[],[],[],[],[(0,7),(2,3),(6,2),(14,1)],[],[(0,8),(15,1)],[(3,3),(5,2)],[],[],[(0,9),(17,1)],[(1,3),(11,2)],[],[],[],[],[],[],[(0,10),(20,1)],[],[],[(5,3)]]
private def domMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 1 (-1) rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_tot : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 < 1 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1 ok_s1 (of_decide_eq_true ok_tot) (by decide) q ob hforb
end C_45_ne11

namespace C_45_38_ne46
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(5,4),(10,38),(11,35),(14,45),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(32,3),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,0,0,0]
private def rows1 : List Int := [15113480,15868564,(-2687245),15054567,(-5467662),19824640,(-3428479),(-1849194),1125666,(-2697445),5832704,34291712,12375157,16373057,20791296,(-27543697),10951878,34717696,11902150,35143680,31309824,21790720,13784181,59277312,12241720,17531896,(-17144825),25722880,15113480,41959424,15113480,(-4109105),17842176,16997609,(-2051343),59867136,15113480,17564597,(-17539797),40255488,15113480,60456960,15113480,33439744,36421632,18136244,15113480,66355200,0]
private def cols1 : List Int := [0,0,0,0,0,0,0,0,(-4196804),(-9370533),(-10887759),(-9447825),(-4358820),0,0,(-9332428),(-13507848),(-14310664),(-13507848),(-9417557),(-51483),(-2165897),(-10845803),(-14310664),(-15113480),(-14310664),(-10845803),(-2098064),(-75062),(-9324590),(-13507848),(-14310664),(-13500011),(-9401882),(-27971),0,(-4061138),(-9306078),0,(-9367696),(-4181129),0,0,0,(-36687),0,0,0,0]
private def b1_0 : Band1 := { d := 2, rate := 4096, bX := (-70), bY := (-70), free := [1,3,7,9,13,15,25,31,33,37,45], frozen := [47,23,35,41,11,17,19,29,39,27,43,21,5], rX := [[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0],[23508,19590,15672,11754,7836,3918,0]], rY := [[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0],[47028,39190,31352,23514,15676,7838,0]], pX := [[0],[23508,19590,15672,11754,7836,3918,0],[47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[117540,113622,109704,105786,101868,97950,94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[141048,137130,133212,129294,125376,121458,117540,113622,109704,105786,101868,97950,94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[164556,160638,156720,152802,148884,144966,141048,137130,133212,129294,125376,121458,117540,113622,109704,105786,101868,97950,94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[188064,184146,180228,176310,172392,168474,164556,160638,156720,152802,148884,144966,141048,137130,133212,129294,125376,121458,117540,113622,109704,105786,101868,97950,94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[211572,207654,203736,199818,195900,191982,188064,184146,180228,176310,172392,168474,164556,160638,156720,152802,148884,144966,141048,137130,133212,129294,125376,121458,117540,113622,109704,105786,101868,97950,94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[235080,231162,227244,223326,219408,215490,211572,207654,203736,199818,195900,191982,188064,184146,180228,176310,172392,168474,164556,160638,156720,152802,148884,144966,141048,137130,133212,129294,125376,121458,117540,113622,109704,105786,101868,97950,94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0],[258588,254670,250752,246834,242916,238998,235080,231162,227244,223326,219408,215490,211572,207654,203736,199818,195900,191982,188064,184146,180228,176310,172392,168474,164556,160638,156720,152802,148884,144966,141048,137130,133212,129294,125376,121458,117540,113622,109704,105786,101868,97950,94032,90114,86196,82278,78360,74442,70524,66606,62688,58770,54852,50934,47016,43098,39180,35262,31344,27426,23508,19590,15672,11754,7836,3918,0]], pY := [[0],[47028,39190,31352,23514,15676,7838,0],[94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[235140,227302,219464,211626,203788,195950,188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[282168,274330,266492,258654,250816,242978,235140,227302,219464,211626,203788,195950,188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[329196,321358,313520,305682,297844,290006,282168,274330,266492,258654,250816,242978,235140,227302,219464,211626,203788,195950,188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[376224,368386,360548,352710,344872,337034,329196,321358,313520,305682,297844,290006,282168,274330,266492,258654,250816,242978,235140,227302,219464,211626,203788,195950,188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[423252,415414,407576,399738,391900,384062,376224,368386,360548,352710,344872,337034,329196,321358,313520,305682,297844,290006,282168,274330,266492,258654,250816,242978,235140,227302,219464,211626,203788,195950,188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[470280,462442,454604,446766,438928,431090,423252,415414,407576,399738,391900,384062,376224,368386,360548,352710,344872,337034,329196,321358,313520,305682,297844,290006,282168,274330,266492,258654,250816,242978,235140,227302,219464,211626,203788,195950,188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0],[517308,509470,501632,493794,485956,478118,470280,462442,454604,446766,438928,431090,423252,415414,407576,399738,391900,384062,376224,368386,360548,352710,344872,337034,329196,321358,313520,305682,297844,290006,282168,274330,266492,258654,250816,242978,235140,227302,219464,211626,203788,195950,188112,180274,172436,164598,156760,148922,141084,133246,125408,117570,109732,101894,94056,86218,78380,70542,62704,54866,47028,39190,31352,23514,15676,7838,0]], mX := 121458, mY := 242978 }
private def b1_1 : Band1 := { d := 3, rate := 8192, bX := (-34), bY := (-28), free := [2,8,26,38], frozen := [47,23,35,41,11,17,44,29,20,32,5,14], rX := [[0,16763366,16704316,16729247,16696479,16545476,13842149],[0,16763366,16576014,16649387,16568177,16535409,16454198],[0,16763366,16576014,16649387,16568177,16535409,16454198],[396391,298087,0,298087,107154,184108,102898]], rY := [[67833,2112218,2152823,2120055,2144986,2112218,0],[314235,476251,443483,0,377947,374028,370110],[314234,476250,443482,0,377946,374028,370109],[872372,839604,806836,0,770150,766231,702992]], pX := [[0],[0,16763366,16704316,16729247,16696479,16545476,13842149],[0,16763366,33526732,33467682,33492613,33459845,33378634,33345866,33264656,33231888,33150677,32999674,30296347],[0,16763366,33526732,50290098,50231048,50255979,50223211,50142000,50109232,50028022,49995254,49914043,49881275,49800065,49767297,49686086,49604875,49453872,46750545],[396391,17159757,33923123,50686489,50627439,50652370,50619602,50538391,50554066,50521298,50440087,50407319,50326109,50293341,50212130,50179362,50098152,50065384,49984173,49951405,49870195,49788984,49707773,49556770,46853443]], pY := [[0],[67833,2112218,2152823,2120055,2144986,2112218,0],[382068,2426453,2588469,2629074,2596306,2621237,2588469,2555701,2522933,2519014,2515096,2482328,370110],[696302,2740687,2902703,3064719,3105324,3072556,3097487,3064719,3031951,2999183,2995265,2991346,2958578,2925810,2893042,2889124,2885205,2852437,740219],[1568674,3613059,3775075,3937091,3977696,3944928,3969859,3937091,3904323,3871555,3867637,3863718,3830950,3798182,3765415,3761496,3757577,3724809,3692041,3659274,3655355,3651436,3618668,3555429,1443211]], mX := 50065384, mY := 3765415 }
private def b1_2 : Band1 := { d := 4, rate := 8192, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[840685,1368013,1406930,1334975,1406930,1319233,0],[0,20261299,20222383,20261299,20228531,20261299,20228531],[0,47115722,47643050,47514478,47643050,47371650,47643050],[527328,0,527328,398756,527328,255928,527328]], rY := [[20809,762312,843252,785824,936219,878790,0],[0,98304,213296,242416,323356,525977,468549],[2022292,2210590,2808927,0,3022223,3120527,3284367],[2022292,2079518,2808927,0,3022223,3120527,3284367]], pX := [[0],[840685,1368013,1406930,1334975,1406930,1319233,0],[840685,21101984,21629312,21668229,21629313,21668229,21635461,21668229,21635461,21668229,21635461,21547764,20228531],[840685,47956407,68217706,68745034,69272362,69311279,69272363,69311279,69278511,69311279,69278511,69311279,69278511,69311279,69278511,69311279,69278511,69190814,67871581],[1368013,48483735,68745034,69272362,69799690,69838607,69799691,69838607,69805839,69838607,69805839,69838607,69805839,69838607,69805839,69838607,69805839,69838607,69805839,69838607,69805839,69838607,69805839,69718142,68398909]], pY := [[0],[20809,762312,843252,785824,936219,878790,0],[20809,762312,860616,975608,1056548,1085668,1288289,1369229,1311801,1462196,1404768,1347339,468549],[2043101,2784604,2972902,3571239,3669543,3784535,3882839,4046679,4144983,4259975,4340915,4408816,4572656,4653596,4596168,4746563,4689135,4631706,3752916],[4065393,4806896,4995194,5593531,5781829,6380166,6478470,6593462,6691766,6855606,6953910,7068902,7167206,7331046,7429350,7544342,7625282,7693183,7857023,7937963,7880535,8030930,7973502,7916073,7037283]], mX := 69805839, mY := 7036134 }
private def b1_3 : Band1 := { d := 5, rate := 16384, bX := (-26), bY := (-24), free := [4,9,24,34], frozen := [44,19,29,39,14], rX := [[0,20095702,20063880,20099486,20048206,20015573,17611077],[0,20095702,20063880,20899227,21056919,21024286,20910983],[1550974,2386322,2354500,2390105,2338825,2306192,0],[0,196608,145328,112695,148300,116478,152084]], rY := [[67833,1784539,1828725,1830279,1782985,1784539,0],[2075194,2009658,1944122,0,1136678,630159,200256],[67833,1784538,1721367,1830278,1782984,1784538,0],[1892098,1826562,1761026,0,1673330,1716840,1669546]], pX := [[0],[0,20095702,20063880,20099486,20048206,20015573,17611077],[0,20095702,40191404,40159582,40994929,41152621,41120799,41156405,41123772,41072492,41039859,40926556,38522060],[1550974,21646676,41742378,42577726,42545904,43381251,43538943,43507121,43542727,43510905,43546510,43513877,43462597,43429964,43378684,43346051,43232748,40926556,38522060],[1550974,21646676,41742378,42577726,42774334,43381251,43577859,43735551,43703729,43739335,43707513,43743118,43710485,43659205,43694811,43662989,43698594,43665961,43614681,43582048,43530768,43498135,43384832,41078640,38674144]], pY := [[0],[67833,1784539,1828725,1830279,1782985,1784539,0],[2143027,3859733,3903919,3905473,3858179,3859733,3794197,3728661,2919663,2921217,2414698,1984795,200256],[2210860,3927566,5644271,5688457,5690011,5734197,5735751,5688457,5690011,5642717,5644271,5578735,5513199,4704201,4705755,4199236,3769333,1984795,200256],[4102958,5819664,7536369,7580555,7582109,7626295,7627849,7580555,7582109,7534815,7536369,7470833,7405297,7406851,7359557,7361111,7313817,7248281,7182745,6422595,6375301,5868782,5438879,3654341,1869802]], mX := 43659205, mY := 7405297 }
private def b1_4 : Band1 := { d := 6, rate := 8192, bX := 0, bY := (-2), free := [], frozen := [47,23,35,41,11,17,29,5], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-32768) }
private def b1_5 : Band1 := { d := 7, rate := 24576, bX := (-30), bY := (-28), free := [6,13,34,48], frozen := [41,20,27], rX := [[0,18960713,18930445,18945039,18914771,18896258,17081587],[210796,180528,781905,751637,766230,18512,0],[0,20913146,20865919,20864365,20839435,20815585,20830178],[0,15532235,15501967,15516560,15486292,15467780,13653108]], rY := [[67833,1293019,1293019,1319301,1370311,1370311,0],[0,1225186,2178971,1139584,3730823,4522255,4573265],[75130,0,152422,152422,203432,229714,229714],[67833,1293019,1293019,1319300,1370310,1370310,0]], pX := [[0],[0,18960713,18930445,18945039,18914771,18896258,17081587],[210796,19171509,19141241,19742618,19712350,19726944,19696676,19711269,19681001,19662488,18914771,18896258,17081587],[210796,21123942,40084655,40054387,40655764,40625496,40640090,40609822,40624415,40594147,40575634,40557122,40526854,40541447,40511179,40492666,39744949,39726436,37911765],[210796,21123942,40084655,55616890,55586622,56187999,56157731,56172325,56142057,56156650,56126382,56140975,56110707,56092195,56073682,56043414,56058007,56027739,56009227,55978959,55960446,55212729,55194216,53379545,51564873]], pY := [[0],[67833,1293019,1293019,1319301,1370311,1370311,0],[67833,1293019,2518205,3471990,3798656,5023842,5815274,5866284,5866284,5892566,5943576,5943576,4573265],[142963,1368149,2593335,3547120,3873786,5098972,5890404,5941414,5967696,6018706,6018706,6069716,6095998,6095998,6147008,6173290,6173290,6173290,4802979],[210796,1435982,2661168,3886354,4840139,5166805,6391991,7183423,7234433,7260715,7311725,7311725,7362735,7389017,7389017,7440027,7466309,7466309,7517318,7543600,7543600,7543600,7543600,6173290,4802979]], mX := 56043414, mY := 7389017 }
private def b1_6 : Band1 := { d := 8, rate := 16384, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[0,119992,54456,104317,32633,0,38781],[0,119992,81211,15675,65536,0,65536],[65536,119992,81211,15675,65536,0,65536]], rY := [[1432874,1367338,1198566,0,1067494,1133030,964258],[299844,234308,299844,131072,65536,0,65536],[299844,365380,299844,131072,65536,0,65536]], pX := [[0],[0,119992,54456,104317,32633,0,38781],[0,119992,239984,201203,224309,185528,119992,185528,119992,169853,104317,65536,104317],[65536,185528,305520,359976,321195,344301,305520,266739,305520,266739,289845,251064,185528,251064,185528,235389,169853,131072,169853]], pY := [[0],[1432874,1367338,1198566,0,1067494,1133030,964258],[1732718,1667182,1732718,1667182,1498410,1432874,1498410,1432874,1264102,1198566,1133030,1198566,1029794],[2032562,2098098,2032562,2098098,2032562,1967026,1798254,1863790,1798254,1732718,1563946,1498410,1563946,1498410,1329638,1264102,1198566,1264102,1095330]], mX := 185528, mY := 1498410 }
private def b1_7 : Band1 := { d := 9, rate := 24576, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[568136,273224,98304,0,98304,323491,148571],[0,18543715,18368795,18270491,18368795,18593982,18419062]], rY := [[444226,149314,51010,0,98304,371528,320518],[444226,149314,51010,0,98304,371528,320518]], pX := [[0],[568136,273224,98304,0,98304,323491,148571],[568136,19111851,18936931,18838627,18936931,19162118,18987198,18692286,18593982,18692286,18917473,18742553,18567633]], pY := [[0],[444226,149314,51010,0,98304,371528,320518],[888452,593540,495236,444226,542530,815754,764744,469832,371528,469832,743056,692046,641036]], mX := 18593982, mY := 371528 }
private def b1_8 : Band1 := { d := 10, rate := 16384, bX := (-10), bY := 0, free := [9], frozen := [19,29,39], rX := [[1638400,1048576,589824,262144,65536,0,65536]], rY := [[0,65536,262144,589824,1048576,1638400,2359296]], pX := [[0],[1638400,1048576,589824,262144,65536,0,65536]], pY := [[0],[0,65536,262144,589824,1048576,1638400,2359296]], mX := 0, mY := 0 }
private def b1_9 : Band1 := { d := 12, rate := 16384, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-65536), mY := 0 }
private def b1_10 : Band1 := { d := 13, rate := 49152, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[2414428,2498476,2330042,2256668,2330042,2367809,0],[0,456185,287750,214377,298425,336193,0],[0,35797182,35759414,35590980,35628748,35712796,35639423]], rY := [[67833,1784538,1587930,1584687,1587930,1784538,0],[433551,436794,332004,0,409296,630159,412741],[196608,199851,196608,0,196608,393216,298155]], pX := [[0],[2414428,2498476,2330042,2256668,2330042,2367809,0],[2414428,2870613,2954661,2786227,2712853,2796901,2834669,2666235,2628467,2666235,2704002,2367809,0],[2414428,38211610,38667795,38751843,38714075,38545641,38594083,38667457,38594084,38425650,38509697,38547465,38474092,38341263,38379031,38416798,38343425,38007232,35639423]], pY := [[0],[67833,1784538,1587930,1584687,1587930,1784538,0],[501384,2218089,2221332,2116542,2021481,2218089,2414697,2218089,2214846,2218089,2414697,2197279,412741],[697992,2414697,2417940,2421183,2417940,2414697,2611305,2614548,2611305,2414697,2611305,2807913,2712852,2608062,2611305,2807913,2712852,2495434,710896]], mX := 38425650, mY := 2414697 }
private def b1_11 : Band1 := { d := 14, rate := 24576, bX := (-6), bY := (-14), free := [13], frozen := [41,27], rX := [[884736,393216,98304,0,98304,393216,884736]], rY := [[4718592,3440640,2359296,1474560,786432,294912,0]], pX := [[0],[884736,393216,98304,0,98304,393216,884736]], pY := [[0],[4718592,3440640,2359296,1474560,786432,294912,0]], mX := 0, mY := (-98304) }
private def b1_12 : Band1 := { d := 15, rate := 32768, bX := (-2), bY := 0, free := [], frozen := [44,29,14], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-131072), mY := 0 }
private def b1_13 : Band1 := { d := 16, rate := 32768, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[1179648,524288,131072,0,131072,226335,357407],[0,24205418,23812202,23681130,23812202,23907465,24038537]], rY := [[1179648,524288,131072,0,131072,0,131072],[1179648,524288,131072,0,131072,0,131072]], pX := [[0],[1179648,524288,131072,0,131072,226335,357407],[1179648,25385066,24991850,24860778,24991850,25087113,25218185,24562825,24169609,24038537,24169609,24264872,24395944]], pY := [[0],[1179648,524288,131072,0,131072,0,131072],[2359296,1703936,1310720,1179648,1310720,1179648,1310720,655360,262144,131072,262144,131072,262144]], mX := 24038537, mY := 131072 }
private def b1_14 : Band1 := { d := 17, rate := 65536, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[2960470,2698326,2903852,3090123,2896015,2633871,0],[0,728328,466184,255320,458347,663873,0]], rY := [[67833,2112218,2355850,2545972,2433142,2220859,0],[337071,423214,210931,0,288223,531855,316261]], pX := [[0],[2960470,2698326,2903852,3090123,2896015,2633871,0],[2960470,3688798,3426654,3632180,3818451,3624343,3362199,3567725,3753996,3559888,3297744,2633871,0]], pY := [[0],[67833,2112218,2355850,2545972,2433142,2220859,0],[404904,2449289,2692921,2883043,2969186,2856356,2644073,2887705,3077827,2964997,2752714,2537120,316261]], mX := 3362199, mY := 2644073 }
private def b1_15 : Band1 := { d := 18, rate := 24576, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-98304) }
private def b1_16 : Band1 := { d := 19, rate := 73728, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[2665558,2370646,2608940,2729675,2601103,2306191,0],[22836,423484,128572,0,120735,359029,22836]], rY := [[67833,1784538,2060938,2185524,2138230,1869668,0],[615227,545029,276467,0,353759,630159,594418]], pX := [[0],[2665558,2370646,2608940,2729675,2601103,2306191,0],[2688394,3089042,2794130,3032424,3153159,3024587,2729675,2967969,3088704,2960132,2665220,2329027,22836]], pY := [[0],[67833,1784538,2060938,2185524,2138230,1869668,0],[683060,2399765,2676165,2800751,2753457,2683259,2414697,2691097,2815683,2779942,2732648,2464086,594418]], mX := 2729675, mY := 2414697 }
private def b1_17 : Band1 := { d := 21, rate := 49152, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-196608) }
private def b1_18 : Band1 := { d := 22, rate := 40960, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-163840), mY := 0 }
private def b1_19 : Band1 := { d := 23, rate := 90112, bX := (-12), bY := (-12), free := [22,45], frozen := [], rX := [[1354839,1715287,2045467,2027292,2029792,1669344,0],[690628,376123,15675,18175,0,330180,690628]], rY := [[67833,1129178,1489626,1483140,1566918,1206470,0],[1205051,961082,600634,0,677926,1038374,1398822]], pX := [[0],[1354839,1715287,2045467,2027292,2029792,1669344,0],[2045467,2405915,2736095,2717920,2720420,2405915,2045467,2405915,2736095,2717920,2720420,2359972,690628]], pY := [[0],[67833,1129178,1489626,1483140,1566918,1206470,0],[1272884,2334229,2694677,2688191,2771969,2528000,2167552,2528000,2888448,2881962,2965740,2605292,1398822]], mX := 2045467, mY := 2167552 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18,b1_19]
private def menus1 : List (List (Nat × Nat)) := [[],[(0,0)],[(1,0)],[(0,1),(2,0)],[(3,0)],[],[(5,0)],[(0,2),(2,1),(6,0)],[(1,1),(7,0)],[(0,3),(3,1),(8,0)],[],[],[(10,0)],[(0,4),(5,1),(11,0)],[],[(0,5),(2,2),(6,1),(13,0)],[(14,0)],[],[(16,0)],[],[],[],[(19,0)],[],[(3,2)],[(0,6),(10,1)],[(1,2),(7,1)],[],[],[],[],[(0,7),(2,3),(6,2),(13,1)],[],[(0,8),(14,1)],[(3,3),(5,2)],[],[],[(0,9),(16,1)],[(1,3),(10,2)],[],[],[],[],[],[],[(0,10),(19,1)],[],[],[(5,3)]]
private def domMs : List Nat := [7575371776,5369036800,18147518514176,18288648687104,88519484115968,16,18288648687104,88047235372288,89679590364160,88029921285376,274877906944,34359738368,18147518514176,89146476467200,35184372088832,89146746999808,18280058228224,8796093022208,18288648687104,140737488355328,32,16384,17738892873216,281474976710656,18289252634112,18348236608768,89679590364160,4,7575371776,8192,7575371776,89146746999808,8,18288648687104,89146746999808,64,7575371776,18288107593216,89146746999808,2,7575371776,4398046511104,7575371776,2199023255552,128,1099513726208,7575371776,1,18288648687104]
private def domL : List (List Nat) := [[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,16,18,21,22,26,27,30,32,39,44],[9,10,11,15,19,21,22,27,29,33,37,39,44],[10,11,19,21,22,26,27,33,39,44,46],[4],[9,10,11,15,19,21,22,27,29,33,37,39,44],[8,10,12,20,21,27,28,34,36,44,46],[10,12,15,21,27,29,36,39,40,44,46],[8,10,12,20,21,28,36,44,46],[38],[35],[10,16,18,21,22,26,27,30,32,39,44],[10,12,20,27,34,36,40,44,46],[45],[10,12,20,21,27,28,34,36,40,44,46],[9,10,11,15,21,22,27,29,37,39,44],[43],[9,10,11,15,19,21,22,27,29,33,37,39,44],[47],[5],[14],[9,10,11,15,19,21,22,27,29,33,37,44],[48],[9,10,11,19,21,22,26,27,30,33,37,39,44],[8,10,12,21,27,36,37,39,44],[10,12,15,21,27,29,36,39,40,44,46],[2],[16,17,18,23,24,25,30,31,32],[13],[16,17,18,23,24,25,30,31,32],[10,12,20,21,27,28,34,36,40,44,46],[3],[9,10,11,15,19,21,22,27,29,33,37,39,44],[10,12,20,21,27,28,34,36,40,44,46],[6],[16,17,18,23,24,25,30,31,32],[9,10,11,12,19,21,27,33,37,39,44],[10,12,20,21,27,28,34,36,40,44,46],[1],[16,17,18,23,24,25,30,31,32],[42],[16,17,18,23,24,25,30,31,32],[41],[7],[8,10,21,40],[16,17,18,23,24,25,30,31,32],[0],[9,10,11,15,19,21,22,27,29,33,37,39,44]]
private def rows2 : List Int := [(-476),(-284),(-1387),(-454),(-1116),4840,(-779),367,161,96,1424,8372,(-723),(-139),5076,590,(-882),8476,(-723),8580,7644,5320,(-403),14472,(-1116),238,163,6280,(-476),10244,(-476),526,4356,77,319,14616,(-476),237,314,9828,(-476),14760,(-476),8164,8892,384,(-476),16200,(-779)]
private def cols2 : List Int := [0,0,0,0,0,0,0,0,3115,1868,1488,1842,3099,0,0,1868,868,672,868,1863,4134,3617,1499,672,476,672,1517,3632,4125,1868,868,672,868,1868,4145,0,3155,1889,0,1863,3115,0,0,0,4123,0,4144,0,0]
private def b2_0 : BandAny := BandAny.b0 6 2 0 (-2) [5,11,17,23,29,35,41,47]
private def b2_1 : BandAny := BandAny.b0 11 10 0 0 [10,21,32,43]
private def b2_2 : BandAny := BandAny.b0 12 4 (-2) 0 [11,23,35,47]
private def b2_3 : BandAny := BandAny.b0 15 8 (-2) 0 [14,29,44]
private def b2_4 : BandAny := BandAny.b0 18 6 0 2 [17,35]
private def b2_5 : BandAny := BandAny.b0 20 8 0 0 [19,39]
private def b2_6 : BandAny := BandAny.b0 21 12 0 (-2) [20,41]
private def b2_7 : BandAny := BandAny.b0 22 10 2 0 [21,43]
private def b2_8 : BandAny := BandAny.b0 24 8 0 0 [23,47]
private def b2_9 : BandAny := BandAny.b1 2 1 (-70) (-70) [1,3,7,9,13,15,25,31,33,37,45] [47,23,35,41,11,17,19,29,39,27,43,21,5] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0
private def b2_10 : BandAny := BandAny.b1 3 2 (-34) (-28) [2,8,26,38] [47,23,35,41,11,17,44,29,20,32,5,14] [[681,691,663,672,663,640,0],[77,86,0,68,0,49,40],[77,86,0,68,0,49,40],[56,47,36,28,18,10,0]] [[14,513,505,505,505,494,0],[0,138,114,11,95,95,95],[0,137,113,10,94,94,94],[67,43,32,24,24,24,0]] [[0],[681,691,663,672,663,640,0],[758,768,777,749,759,749,740,731,721,712,703,680,40],[835,845,854,863,836,845,835,827,817,808,799,789,780,771,761,752,743,720,80],[891,901,910,919,910,901,892,883,874,864,855,846,837,827,818,809,799,790,781,771,762,753,743,720,80]] [[0],[14,513,505,505,505,494,0],[14,513,651,643,643,643,632,608,600,600,600,589,95],[14,513,651,788,780,780,780,769,745,737,737,737,726,702,694,694,694,683,189],[81,580,718,855,847,847,847,836,812,804,804,804,793,769,761,761,761,750,726,718,718,718,707,683,189]] 791 761
private def b2_11 : BandAny := BandAny.b1 4 2 (-28) (-20) [3,7,15,31] [47,23,35,11,19,39,27,43] [[296,315,334,315,334,294,0],[0,19,0,19,11,19,11],[0,19,38,30,38,30,38],[8,0,8,0,8,0,8]] [[14,193,212,203,238,198,0],[0,24,43,62,107,131,150],[209,233,273,0,316,340,380],[0,24,64,83,107,131,171]] [[0],[296,315,334,315,334,294,0],[296,315,334,353,334,353,345,353,345,353,345,305,11],[296,315,334,353,372,391,383,391,383,391,383,391,383,391,383,391,383,343,49],[304,323,342,361,380,399,391,399,391,399,391,399,391,399,391,399,391,399,391,399,391,399,391,351,57]] [[0],[14,193,212,203,238,198,0],[14,193,217,236,255,300,324,343,362,369,388,348,150],[223,402,426,466,490,509,533,573,597,616,640,680,704,723,742,749,768,728,530],[223,402,426,466,490,530,554,573,597,637,661,680,704,744,768,787,811,851,875,894,913,920,939,899,701]] 391 672
private def b2_12 : BandAny := BandAny.b1 5 4 (-26) (-24) [4,9,24,34] [44,19,29,39,14] [[348,555,539,545,535,535,0],[11,16,0,208,248,232,205],[313,555,539,545,534,534,0],[0,16,32,31,31,21,27]] [[15,433,394,433,419,415,0],[515,501,497,0,284,133,50],[14,433,394,433,419,414,0],[421,433,419,0,397,395,381]] [[0],[348,555,539,545,535,535,0],[359,566,571,556,763,803,787,793,783,783,767,740,205],[672,914,1121,1126,1111,1318,1358,1342,1348,1338,1338,1328,1328,1317,1317,1301,1274,740,205],[672,914,1121,1137,1153,1318,1358,1374,1390,1389,1389,1379,1385,1369,1375,1365,1365,1355,1355,1344,1344,1328,1301,767,232]] [[0],[15,433,394,433,419,415,0],[530,948,934,948,934,930,916,912,703,699,548,465,50],[544,963,1381,1367,1381,1367,1381,1367,1363,1349,1345,1331,1326,1118,1113,962,879,465,50],[965,1384,1802,1814,1802,1814,1802,1814,1800,1796,1782,1778,1764,1759,1745,1740,1726,1721,1707,1508,1494,1343,1260,846,431]] 1369 1764
private def b2_13 : BandAny := BandAny.b1 7 6 (-30) (-28) [6,13,34,48] [41,20,27] [[278,435,424,424,419,414,0],[27,21,178,173,168,6,0],[0,157,152,147,142,137,131],[440,434,424,424,419,414,0]] [[14,313,297,313,323,313,0],[0,299,545,302,908,1108,1123],[43,0,63,53,63,78,63],[15,313,298,313,323,313,0]] [[0],[278,435,424,424,419,414,0],[305,462,456,613,608,603,597,592,587,582,420,414,0],[305,462,619,614,770,765,760,755,750,745,740,734,729,724,719,713,551,545,131],[745,902,1059,1054,1210,1205,1200,1195,1190,1185,1180,1174,1169,1164,1159,1154,1148,1143,1138,1133,1127,965,959,545,131]] [[0],[14,313,297,313,323,313,0],[14,313,612,858,922,1221,1421,1436,1421,1436,1446,1436,1123],[57,356,655,901,965,1264,1464,1479,1484,1499,1489,1499,1514,1499,1514,1524,1514,1499,1186],[72,371,670,968,1214,1279,1577,1777,1792,1797,1812,1802,1812,1827,1812,1827,1837,1827,1837,1847,1837,1827,1812,1499,1186]] 1154 1812
private def b2_14 : BandAny := BandAny.b1 10 4 (-10) 0 [9] [19,29,39] [[400,256,144,64,16,0,16]] [[0,16,64,144,256,400,576]] [[0],[400,256,144,64,16,0,16]] [[0],[0,16,64,144,256,400,576]] 0 0
private def b2_15 : BandAny := BandAny.b1 14 6 (-6) (-14) [13] [41,27] [[216,96,24,0,24,96,216]] [[1152,840,576,360,192,72,0]] [[0],[216,96,24,0,24,96,216]] [[0],[1152,840,576,360,192,72,0]] 0 (-24)
private def b2_16 : BandAny := BandAny.b2 9 6 (-4) (-4) 65 8 26 [35,17,44] [(10,30),(12,111),(15,54),(21,150),(27,41),(29,54),(36,49),(39,52),(40,132),(44,3),(46,0)] [(10,29),(12,110),(15,53),(21,149),(27,40),(29,53),(36,48),(39,51),(40,131),(44,2),(46,0)]
private def b2_17 : BandAny := BandAny.b2 16 8 (-6) (-6) 38 15 31 [47] [(10,224),(12,96),(20,32),(21,422),(27,0),(28,326),(34,32),(36,134),(40,96),(44,70),(46,70)] [(10,224),(12,96),(20,32),(21,422),(27,0),(28,326),(34,32),(36,134),(40,96),(44,70),(46,70)]
private def b2_18 : BandAny := BandAny.b2 17 16 0 0 795 16 33 [] [(9,635),(10,690),(11,660),(15,635),(21,181),(22,680),(27,167),(29,635),(37,614),(39,640),(44,0)] [(9,155),(10,115),(11,181),(15,155),(19,160),(21,86),(22,104),(27,71),(29,155),(33,155),(37,134),(39,160),(44,0)]
private def b2_19 : BandAny := BandAny.b2 19 18 0 0 635 18 37 [] [(9,555),(10,595),(11,581),(15,555),(19,560),(21,166),(22,584),(27,151),(29,555),(33,555),(37,534),(39,560),(44,0)] [(9,75),(10,19),(11,101),(12,152),(19,80),(21,70),(27,55),(33,75),(37,54),(39,80),(44,0)]
private def b2_20 : BandAny := BandAny.b2 23 22 0 0 552 22 45 [] [(9,395),(10,403),(11,421),(15,395),(19,400),(21,134),(22,392),(27,119),(29,395),(33,395),(37,374),(44,0)] [(8,245),(10,0),(21,211),(40,245)]
private def b2_21 : BandAny := BandAny.b3 8 4 (-6) (-4) 1894 7 15 31 [47,23,39] [(8,347),(10,0),(12,256),(20,189),(21,353),(27,189),(28,337),(34,178),(36,307),(44,296),(46,211)] [(10,0),(12,497),(20,626),(21,352),(27,589),(28,512),(34,616),(36,498),(40,470),(44,707),(46,643)] [(10,0),(12,789),(20,930),(21,655),(27,892),(28,815),(34,919),(36,801),(40,773),(44,1010),(46,946)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),347,(-1),844,(-1),497,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),973,(-1),626,(-1),882,(-1)],[(-1),699,(-1),353,(-1),850,(-1),936,(-1),589,(-1),845,(-1)],[(-1),859,(-1),512,(-1),834,979,963,(-1),616,(-1),872,815],[(-1),(-1),845,(-1),498,(-1),963,(-1),470,(-1),726,(-1),805],[865,(-1),(-1),1054,(-1),990,969,963,(-1),899,(-1),659,805],[(-1),851,(-1),(-1),(-1),823,953,896,922,(-1),837,659,(-1)],[(-1),835,1060,(-1),996,807,(-1),923,896,(-1),832,648,(-1)],[(-1),(-1),1044,(-1),980,(-1),777,(-1),912,(-1),827,(-1),(-1)],[(-1),(-1),(-1),1014,(-1),950,(-1),766,(-1),681,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),939,(-1),(-1),(-1),(-1),(-1),(-1)]]
private def b2_22 : BandAny := BandAny.b3 13 12 0 0 898 12 25 38 [] [(10,595),(16,535),(18,535),(21,166),(22,584),(26,566),(27,151),(30,535),(32,535),(39,560),(44,0)] [(8,135),(10,18),(12,151),(21,69),(27,55),(36,95),(37,54),(39,79),(44,0)] [(10,0),(12,261),(20,196),(21,187),(27,239),(28,157),(34,205),(36,223),(40,282),(44,212),(46,199)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),730,(-1),(-1),(-1),746,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),670,(-1),670,(-1),686,(-1),686,(-1),(-1),(-1)],[(-1),301,719,664,602,317,735,286,584,650,717,302,(-1)],[(-1),(-1),604,670,604,670,(-1),686,590,686,590,(-1),(-1)],[(-1),653,(-1),(-1),690,695,221,674,(-1),711,(-1),621,(-1)],[(-1),(-1),604,630,604,630,614,151,614,(-1),590,(-1),(-1)],[(-1),261,679,638,629,663,661,620,205,645,615,(-1),(-1)],[(-1),(-1),166,630,589,630,614,566,614,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),535,655,614,(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),95,54,(-1),560,(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def bands2 : List BandAny := [b2_0,b2_1,b2_2,b2_3,b2_4,b2_5,b2_6,b2_7,b2_8,b2_9,b2_10,b2_11,b2_12,b2_13,b2_14,b2_15,b2_16,b2_17,b2_18,b2_19,b2_20,b2_21,b2_22]
private def menus2 : List (List Nat) := [[],[9],[10],[9,11],[12],[],[13],[9,11,21],[10,16],[9,12,14],[],[],[22],[9,13,15],[],[9,11,17,21],[18],[],[19],[],[],[],[20],[],[12],[9,22],[10,16],[],[],[],[],[9,11,17,21],[],[9,18],[12,13],[],[],[9,19],[10,22],[],[],[],[],[],[],[9,20],[],[],[13]]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 4096 23042 rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - 4096 * (4 * (57192 + 1)) ≤ 23042)) = true := by rfl
private theorem ok_dm : checkDomMasks domL domMs = true := by rfl
private theorem ok_domL : domL.length = 49 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s2 : checkS2 pins 1 rows2 cols2 domL bands2 menus2 = true := by rfl
private theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < 1 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2
    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb
end C_45_38_ne46

namespace C_45_38_eq46
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(5,4),(10,38),(11,35),(14,45),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(32,3),(35,6),(39,1),(41,42),(43,41),(44,7),(45,12),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rows1 : List Int := [15017121,15803553,(-2484117),14943216,(-6251730),19824640,(-2749286),18323160,1415780,(-3260466),5832704,34291712,12234161,14913574,20791296,19625915,10847216,34717696,11797488,35143680,31309824,21790720,16476557,59277312,12073648,17616783,17560019,25722880,15017121,41959424,15017121,(-26579586),17842176,17047829,(-2036152),59867136,15017121,17534207,(-1066925),40255488,15017121,60456960,15017121,33439744,36421632,15335424,15017121,66355200,1]
private def cols1 : List Int := [0,0,0,0,0,0,0,0,(-4155789),(-9283981),(-10816767),(-9362221),0,0,0,(-9218445),(-13411489),(-14214305),(-13411489),(-9362221),135206,(-2141464),(-10742157),(-14214305),(-15017121),(-14214305),(-10797006),(-1912794),(-60696),(-9218445),(-13411489),(-14214305),(-13411489),(-9362221),137928,0,(-4069382),(-9218445),0,(-9296685),(-4089043),0,0,0,(-32163),0,0,0,0]
private def b1_0 : Band1 := { d := 3, rate := 8192, bX := (-34), bY := (-28), free := [2,8,26,38], frozen := [47,23,35,41,11,17,44,29,20,32,5,14], rX := [[0,16406383,16308079,16340847,16308079,16174587,13545585],[0,16406383,16308079,16340847,16308079,16275311,16242543],[0,262144,163840,196608,163840,131072,98304],[229376,262144,0,327680,83684,262144,229376]], rY := [[228670,2193843,2241735,2202917,2241735,2248692,0],[249843,405819,319412,0,286644,293601,293601],[249843,405819,318807,0,286644,293601,293601],[784516,698110,665342,0,672299,672299,585892]], pX := [[0],[0,16406383,16308079,16340847,16308079,16174587,13545585],[0,16406383,32812766,32714462,32747230,32714462,32681694,32648926,32616158,32583390,32550622,32417130,29788128],[0,16406383,32812766,33074910,32976606,33009374,32976606,32943838,32911070,32878302,32845534,32812766,32779998,32747230,32714462,32681694,32648926,32515434,29886432],[229376,16635759,33042142,33304286,33337054,33238750,33402590,33304286,33337054,33304286,33271518,33238750,33205982,33173214,33140446,33107678,33074910,33042142,33009374,32976606,32943838,32911070,32878302,32744810,30115808]], pY := [[0],[228670,2193843,2241735,2202917,2241735,2248692,0],[478513,2443686,2599662,2647554,2608736,2647554,2654511,2568104,2535336,2535336,2542293,2542293,293601],[728356,2693529,2849505,3005481,3053373,3014555,3053373,3060330,2973923,2941155,2941155,2948112,2948112,2861705,2828937,2835894,2835894,2835894,587202],[1512872,3478045,3634021,3789997,3837889,3799071,3837889,3844846,3758440,3725672,3725672,3732629,3732629,3646222,3613454,3620411,3620411,3620411,3534004,3508193,3508193,3508193,3508193,3421786,1173094]], mX := 33042142, mY := 3613454 }
private def b1_1 : Band1 := { d := 4, rate := 8192, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[1182471,1305578,1338346,1272810,1338346,1240042,0],[0,123107,93969,126737,93969,126737,97598],[0,32768,155875,24803,155875,126737,159505],[0,46153678,46448590,46317518,46448590,46419451,46452219]], rY := [[228670,883123,981427,924965,1080336,1026899,0],[941803,1040107,1138411,0,1237320,1335624,1247806],[2348104,2172669,3032199,0,3228807,2992474,3490951],[2260891,2088683,2944986,0,3141594,2992474,3403738]], pX := [[0],[1182471,1305578,1338346,1272810,1338346,1240042,0],[1182471,1305578,1428685,1461453,1432315,1465083,1432315,1465083,1435944,1465083,1435944,1337640,97598],[1182471,1305578,1428685,1461453,1584560,1617328,1588190,1620958,1588190,1620958,1591820,1624588,1591820,1624588,1595449,1624588,1595449,1497145,257103],[1182471,47336149,47631061,47754168,47877275,47910043,48033150,48065918,48036780,48069548,48036780,48069548,48040410,48073178,48040410,48073178,48044039,48076807,48044039,48076807,48047668,48076807,48047668,47949364,46709322]], pY := [[0],[228670,883123,981427,924965,1080336,1026899,0],[1170473,1824926,1923230,2021534,2119838,2120443,2218747,2317051,2317656,2415960,2362523,2274705,1247806],[3518577,4173030,4271334,4857125,4955429,5053733,5152037,5315877,5414181,5512485,5610789,5611394,5709698,5808002,5808607,5906911,5853474,5765656,4738757],[5779468,6433921,6532225,7118016,7216320,7802111,7900415,7998719,8097023,8260863,8359167,8457471,8555775,8719615,8817919,8916223,9014527,9015132,9113436,9211740,9212345,9310649,9257212,9169394,8142495]], mX := 48040410, mY := 8424703 }
private def b1_2 : Band1 := { d := 5, rate := 16384, bX := (-26), bY := (-24), free := [4,9,24,34], frozen := [44,19,29,39,14], rX := [[0,20613996,20656141,20698285,20656141,20548460,18325378],[0,20613996,20656141,21370181,21534021,21576165,21438338],[1574578,2288618,2330762,2372907,2330762,2223082,0],[0,196608,154463,196608,226654,280897,323042]], rY := [[228670,1866163,1884916,2025062,1963156,1921011,0],[2201606,2072147,2006611,16838,1188016,518944,0],[228670,1866163,1884916,2025062,1963156,1921011,0],[1899637,1770178,1704642,0,1600591,1558446,1496540]], pX := [[0],[0,20613996,20656141,20698285,20656141,20548460,18325378],[0,20613996,41227992,41270137,41984177,42148017,42190162,42232306,42274450,42232306,42124625,41986798,39763716],[1574578,22188574,42802570,43516610,43558755,44272795,44436635,44478780,44520924,44563069,44605213,44647357,44605213,44563068,44455388,44347707,44209880,41986798,39763716],[1574578,22188574,42802570,43516610,43713218,44272795,44469403,44633243,44675388,44717532,44759677,44801821,44843965,44801822,44843966,44886111,44928255,44970399,44928255,44886110,44778430,44670749,44532922,42309840,40086758]], pY := [[0],[228670,1866163,1884916,2025062,1963156,1921011,0],[2430276,4067769,4086522,4226668,4164762,4122617,3993158,3927622,3151172,3109027,2439955,1921011,0],[2658946,4296439,5933932,5952685,6092831,6111584,6251730,6189824,6147679,6085773,6043628,5914169,5848633,5072183,5030038,4360966,3842022,1921011,0],[4558583,6196076,7833569,7852322,7992468,8011221,8151367,8089461,8047316,7985410,7943265,7813806,7748270,7706125,7644219,7602074,7540168,7410709,7345173,6588484,6526578,5857506,5338562,3417551,1496540]], mX := 44801822, mY := 7748270 }
private def b1_3 : Band1 := { d := 6, rate := 8192, bX := 0, bY := (-2), free := [], frozen := [47,23,35,41,11,17,29,5], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-32768) }
private def b1_4 : Band1 := { d := 7, rate := 24576, bX := (-30), bY := (-28), free := [6,13,34,48], frozen := [41,20,27], rX := [[0,18083298,18050530,18080576,18047808,18017762,16286200],[30046,0,2153715,2120947,2150993,1478190,794297],[0,20871099,20841053,20808285,20778239,20745471,20775517],[0,15334012,15301244,15331290,15298522,15268476,13536915]], rY := [[228671,1374643,1404689,1446531,1482929,1518419,0],[0,2840935,2870981,2751706,4411682,4441728,4489922],[0,201,72795,108285,144683,186525,216571],[228670,1374643,1404689,1446531,1482928,1518419,0]], pX := [[0],[0,18083298,18050530,18080576,18047808,18017762,16286200],[30046,18113344,18083298,20237013,20204245,20234291,20201523,20231569,20198801,20168755,19495952,18812059,17080497],[30046,20901145,38984443,38954397,41108112,41078066,41105390,41075344,41102668,41072622,41039854,41009808,40977040,41007086,40974318,40944272,40271469,39587576,37856014],[30046,20901145,38984443,54318455,54288409,56442124,56412078,56439402,56409356,56436680,56406634,56433958,56403912,56371144,56341098,56308330,56338376,56305608,56275562,56242794,56212748,55539945,54856052,53124491,51392929]], pY := [[0],[228671,1374643,1404689,1446531,1482929,1518419,0],[228671,3069606,4215578,4245624,4640353,5786325,5816371,5864565,5894611,5936453,5972851,6008341,4489922],[228671,3069606,4215578,4245624,4640353,5786325,5816371,5864565,5894611,5937360,5972851,6009248,6051090,6081136,6122978,6159376,6194866,6224912,4706493],[457341,3298276,4444249,5590221,5620267,6014996,7160968,7191014,7239208,7269254,7312003,7347494,7383891,7425733,7455779,7497621,7534019,7569509,7605907,7642304,7677795,7713285,7743331,6224912,4706493]], mX := 56308330, mY := 7455779 }
private def b1_5 : Band1 := { d := 8, rate := 16384, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[24501,90037,24501,87314,21778,0,21778],[0,5445,68259,2723,65536,0,65536],[65536,90036,68258,2722,65536,0,65536]], rY := [[504627,439091,275856,210320,144784,163235,0],[341392,275856,294307,131072,65536,0,18451],[341392,359843,294307,131072,65536,0,18451]], pX := [[0],[24501,90037,24501,87314,21778,0,21778],[24501,90037,95482,158296,92760,155573,90037,155573,90037,152850,87314,65536,87314],[90037,155573,180073,223832,248332,226554,245609,223832,245609,223832,242886,221109,155573,221109,155573,218386,152850,131072,152850]], pY := [[0],[504627,439091,275856,210320,144784,163235,0],[846019,780483,798934,733398,570163,504627,523078,457542,294307,228771,163235,181686,18451],[1187411,1205862,1140326,1158777,1093241,1027705,864470,882921,817385,751849,588614,523078,541529,475993,312758,247222,181686,200137,36902]], mX := 155573, mY := 523078 }
private def b1_6 : Band1 := { d := 9, rate := 24576, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[170797,269101,98304,0,98304,313766,142969],[142969,269101,98304,0,98304,313766,142969]], rY := [[502611,207699,98304,0,98304,339578,230183],[502611,207699,98304,0,98304,339578,230183]], pX := [[0],[170797,269101,98304,0,98304,313766,142969],[313766,439898,538202,367405,269101,484563,582867,412070,313766,412070,627532,456735,285938]], pY := [[0],[502611,207699,98304,0,98304,339578,230183],[1005222,710310,600915,502611,600915,842189,732794,437882,339578,437882,679156,569761,460366]], mX := 313766, mY := 339578 }
private def b1_7 : Band1 := { d := 10, rate := 16384, bX := (-10), bY := 0, free := [9], frozen := [19,29,39], rX := [[1638400,1048576,589824,262144,65536,0,65536]], rY := [[0,65536,262144,589824,1048576,1638400,2359296]], pX := [[0],[1638400,1048576,589824,262144,65536,0,65536]], pY := [[0],[0,65536,262144,589824,1048576,1638400,2359296]], mX := 0, mY := 0 }
private def b1_8 : Band1 := { d := 12, rate := 16384, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-65536), mY := 0 }
private def b1_9 : Band1 := { d := 13, rate := 49152, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[2324612,2434814,2238206,2212394,2238206,2301322,0],[280293,343409,146801,120990,146801,257002,0],[0,19289261,19263450,19066842,19177043,19202855,19177043]], rY := [[228670,1866163,1724403,1718354,1724403,1921011,0],[476396,482445,273940,0,352180,527917,247726],[281704,308624,196608,0,157488,354096,251658]], pX := [[0],[2324612,2434814,2238206,2212394,2238206,2301322,0],[2604905,2715107,2778223,2581615,2555804,2581615,2691816,2495208,2469396,2495208,2558324,2301322,0],[2604905,21894166,22004368,22067484,22041673,21892150,21955266,21981078,21955266,21758659,21868859,21894671,21868859,21672251,21735367,21761179,21735367,21478365,19177043]], pY := [[0],[228670,1866163,1724403,1718354,1724403,1921011,0],[705066,2342559,2348608,2206848,2200799,2397407,2403456,2252320,2246271,2273191,2448928,2168737,247726],[986770,2624263,2651183,2657232,2545216,2679111,2706031,2712080,2600266,2554895,2751503,2757552,2655114,2600367,2627287,2803024,2700586,2420395,499384]], mX := 21758659, mY := 2554895 }
private def b1_10 : Band1 := { d := 14, rate := 24576, bX := (-6), bY := (-14), free := [13], frozen := [41,27], rX := [[884736,393216,98304,0,98304,393216,884736]], rY := [[4718592,3440640,2359296,1474560,786432,294912,0]], pX := [[0],[884736,393216,98304,0,98304,393216,884736]], pY := [[0],[4718592,3440640,2359296,1474560,786432,294912,0]], mX := 0, mY := (-98304) }
private def b1_11 : Band1 := { d := 15, rate := 32768, bX := (-2), bY := 0, free := [], frozen := [44,29,14], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-131072), mY := 0 }
private def b1_12 : Band1 := { d := 16, rate := 32768, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[0,524288,131072,0,131072,349357,480429],[480429,524288,131072,0,131072,262144,480429]], rY := [[1179648,524288,131072,0,131072,0,131072],[1179648,524288,131072,0,131072,0,131072]], pX := [[0],[0,524288,131072,0,131072,349357,480429],[480429,1004717,1048576,655360,611501,829786,960858,1004717,611501,480429,611501,829786,960858]], pY := [[0],[1179648,524288,131072,0,131072,0,131072],[2359296,1703936,1310720,1179648,1310720,1179648,1310720,655360,262144,131072,262144,131072,262144]], mX := 480429, mY := 131072 }
private def b1_13 : Band1 := { d := 17, rate := 65536, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[2878442,2616298,2812906,3009514,2812906,2550762,0],[0,650218,388074,191466,388074,584682,0]], rY := [[228670,2193843,2455987,2661669,2534227,2337619,0],[385050,384142,187534,0,265774,527918,156379]], pX := [[0],[2878442,2616298,2812906,3009514,2812906,2550762,0],[2878442,3528660,3266516,3463124,3659732,3463124,3200980,3397588,3594196,3397588,3135444,2550762,0]], pY := [[0],[228670,2193843,2455987,2661669,2534227,2337619,0],[613720,2578893,2841037,3046719,3045811,2918369,2721761,2983905,3189587,3062145,2865537,2493998,156379]], mX := 3200980, mY := 2721761 }
private def b1_14 : Band1 := { d := 18, rate := 24576, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-98304) }
private def b1_15 : Band1 := { d := 19, rate := 73728, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[2545620,2288618,2517994,2649066,2517994,2223082,0],[103446,425984,131072,0,131072,360448,103446]], rY := [[228670,1866163,2161075,2301221,2239315,2009939,0],[679962,482446,253070,0,331310,626222,451291]], pX := [[0],[2545620,2288618,2517994,2649066,2517994,2223082,0],[2649066,2971604,2714602,2943978,3075050,2943978,2649066,2878442,3009514,2878442,2621440,2326528,103446]], pY := [[0],[228670,1866163,2161075,2301221,2239315,2009939,0],[908632,2546125,2841037,2981183,2919277,2721761,2492385,2787297,2927443,2865537,2690606,2461230,451291]], mX := 2649066, mY := 2492385 }
private def b1_16 : Band1 := { d := 21, rate := 49152, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-196608) }
private def b1_17 : Band1 := { d := 22, rate := 40960, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-163840), mY := 0 }
private def b1_18 : Band1 := { d := 23, rate := 90112, bX := (-10), bY := (-2), free := [22], frozen := [45], rX := [[9011200,5767168,3244032,1441792,360448,0,360448]], rY := [[360448,0,360448,1441792,3244032,5767168,9011200]], pX := [[0],[9011200,5767168,3244032,1441792,360448,0,360448]], pY := [[0],[360448,0,360448,1441792,3244032,5767168,9011200]], mX := 0, mY := 0 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18]
private def menus1 : List (List (Nat × Nat)) := [[],[],[(0,0)],[(1,0)],[(2,0)],[],[(4,0)],[(1,1),(5,0)],[(0,1),(6,0)],[(2,1),(7,0)],[],[],[(9,0)],[(4,1),(10,0)],[],[(1,2),(5,1),(12,0)],[(13,0)],[],[(15,0)],[],[],[],[(18,0)],[],[(2,2)],[(9,1)],[(0,2),(6,1)],[],[],[],[],[(1,3),(5,2),(12,1)],[],[(13,1)],[(2,3),(4,2)],[],[],[(15,1)],[(0,3),(9,2)],[],[],[],[],[],[],[],[],[],[(4,3)]]
private def domMs : List Nat := [7575371776,5369036800,88516262691840,18288648687104,18288178892288,16,18288648687104,89146746995968,89687643917568,89129432909056,274877906944,34359738368,88524853152768,89078027519232,35184372088832,89146746995968,18289722494464,8796093022208,18288648687104,140737488355328,32,16384,137975824384,281474976710656,18288178892288,19456338693888,89687643917568,4,7575371776,8192,7575371776,89146746995968,8,18288648687104,89146746995968,64,7575371776,18357363969792,89146746995968,2,7575371776,4398046511104,7575371776,2199023255552,128,4096,7575371776,1,18288648687104]
private def domL : List (List Nat) := [[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,16,18,21,22,26,27,30,32,39,44,46],[9,10,11,15,19,21,22,27,29,33,37,39,44],[9,10,11,19,21,22,26,27,33,37,39,44],[4],[9,10,11,15,19,21,22,27,29,33,37,39,44],[8,10,20,21,27,28,34,36,40,44,46],[8,10,11,19,21,27,33,36,39,40,44,46],[8,10,20,21,28,36,40,44,46],[38],[35],[10,11,16,18,19,21,22,26,27,30,32,33,39,44,46],[8,10,20,21,27,28,34,40,44,46],[45],[8,10,20,21,27,28,34,36,40,44,46],[9,10,11,15,16,19,21,22,27,29,30,33,37,39,44],[43],[9,10,11,15,19,21,22,27,29,33,37,39,44],[47],[5],[14],[29,37],[48],[9,10,11,19,21,22,26,27,33,37,39,44],[8,9,10,11,19,21,27,33,36,37,39,40,44],[8,10,11,19,21,27,33,36,39,40,44,46],[2],[16,17,18,23,24,25,30,31,32],[13],[16,17,18,23,24,25,30,31,32],[8,10,20,21,27,28,34,36,40,44,46],[3],[9,10,11,15,19,21,22,27,29,33,37,39,44],[8,10,20,21,27,28,34,36,40,44,46],[6],[16,17,18,23,24,25,30,31,32],[8,9,10,11,15,19,21,27,29,33,36,37,39,44],[8,10,20,21,27,28,34,36,40,44,46],[1],[16,17,18,23,24,25,30,31,32],[42],[16,17,18,23,24,25,30,31,32],[41],[7],[12],[16,17,18,23,24,25,30,31,32],[0],[9,10,11,15,19,21,22,27,29,33,37,39,44]]
private def rows2 : List Int := [2659,2851,1705,2671,1951,4840,2322,3456,3317,3201,1424,8372,2397,2977,5076,3723,2260,8476,2421,8580,7644,5320,3003,14472,1951,3375,3316,6280,2659,10244,2659,3653,4356,3220,3463,14616,2659,3376,3461,9828,2659,14760,2659,8164,8892,3744,2659,16200,2322]
private def cols2 : List Int := [0,0,0,0,0,0,0,0,0,(-1249),(-1637),(-1271),0,0,0,(-1236),(-2267),(-2463),(-2267),(-1271),1047,507,(-1605),(-2463),(-2659),(-2463),(-1627),549,1015,(-1231),(-2267),(-2463),(-2267),(-1266),1062,0,41,(-1231),0,(-1253),13,0,0,0,980,0,1004,0,0]
private def b2_0 : BandAny := BandAny.b0 6 2 0 (-2) [5,11,17,23,29,35,41,47]
private def b2_1 : BandAny := BandAny.b0 11 10 0 0 [10,21,32,43]
private def b2_2 : BandAny := BandAny.b0 12 4 (-2) 0 [11,23,35,47]
private def b2_3 : BandAny := BandAny.b0 15 8 (-2) 0 [14,29,44]
private def b2_4 : BandAny := BandAny.b0 18 6 0 2 [17,35]
private def b2_5 : BandAny := BandAny.b0 20 8 0 0 [19,39]
private def b2_6 : BandAny := BandAny.b0 21 12 0 (-2) [20,41]
private def b2_7 : BandAny := BandAny.b0 22 10 2 0 [21,43]
private def b2_8 : BandAny := BandAny.b0 24 8 0 0 [23,47]
private def b2_9 : BandAny := BandAny.b1 2 1 (-68) (-60) [1,3,7,9,13,15,25,31,33,37] [47,23,35,41,11,17,19,29,39,27,43,21,5,45] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0
private def b2_10 : BandAny := BandAny.b1 3 2 (-34) (-28) [2,8,26,38] [47,23,35,41,11,17,44,29,20,32,5,14] [[687,679,655,663,655,613,0],[48,40,32,24,16,8,0],[48,40,32,24,16,8,0],[48,40,32,24,16,8,0]] [[41,533,555,549,555,555,0],[0,123,115,28,107,107,107],[0,123,115,28,107,107,107],[24,16,8,8,8,8,0]] [[0],[687,679,655,663,655,613,0],[735,727,719,711,703,695,687,679,671,663,655,613,0],[783,775,767,759,751,743,735,727,719,711,703,695,687,679,671,663,655,613,0],[831,823,815,807,799,791,783,775,767,759,751,743,735,727,719,711,703,695,687,679,671,663,655,613,0]] [[0],[41,533,555,549,555,555,0],[41,533,656,678,672,678,678,670,662,662,662,662,107],[41,533,656,779,801,795,801,801,793,785,785,785,785,777,769,769,769,769,214],[65,557,680,803,825,819,825,825,817,809,809,809,809,801,793,793,793,793,785,777,777,777,777,769,214]] 695 793
private def b2_11 : BandAny := BandAny.b1 4 2 (-28) (-20) [3,7,15,31] [47,23,35,11,19,39,27,43] [[286,289,292,273,287,271,0],[58,61,0,56,48,51,43],[7,10,13,5,8,0,3],[0,8,32,24,27,19,22]] [[41,213,229,229,251,248,0],[0,24,40,56,96,112,134],[201,236,268,0,308,332,372],[0,24,56,72,96,120,160]] [[0],[286,289,292,273,287,271,0],[344,347,350,353,345,348,340,343,335,338,330,314,43],[351,354,357,360,363,366,358,361,353,356,348,351,343,346,338,341,333,317,46],[351,359,383,386,389,392,395,398,390,393,385,388,380,383,375,378,370,373,365,368,360,363,355,339,68]] [[0],[41,213,229,229,251,248,0],[41,213,237,253,269,309,325,347,363,363,385,382,134],[242,414,449,481,505,521,545,585,609,625,641,681,697,719,735,735,757,754,506],[242,414,449,481,505,537,561,585,609,641,665,681,705,745,769,785,801,841,857,879,895,895,917,914,666]] 375 673
private def b2_12 : BandAny := BandAny.b1 5 4 (-26) (-24) [4,9,24,34] [44,19,29,39,14] [[370,529,545,561,540,511,0],[0,16,32,191,231,231,244],[370,529,545,561,540,511,0],[0,112,125,125,141,157,173]] [[41,453,469,517,491,475,0],[537,511,495,20,279,155,0],[41,453,469,517,491,475,0],[103,99,83,58,42,16,0]] [[0],[370,529,545,561,540,511,0],[370,529,545,561,720,760,776,792,792,805,784,755,244],[740,899,1058,1074,1090,1249,1289,1305,1321,1337,1353,1353,1366,1345,1324,1295,1266,755,244],[740,899,1058,1170,1186,1249,1361,1401,1417,1433,1449,1465,1478,1478,1494,1510,1526,1526,1539,1518,1497,1468,1439,928,417]] [[0],[41,453,469,517,491,475,0],[578,990,1006,1054,1028,1012,986,970,770,754,630,475,0],[619,1031,1443,1459,1507,1523,1571,1545,1529,1503,1487,1461,1445,1245,1229,1105,950,475,0],[722,1134,1546,1562,1610,1626,1674,1670,1654,1629,1613,1587,1571,1545,1529,1503,1487,1461,1445,1245,1229,1105,950,475,0]] 1478 1571
private def b2_13 : BandAny := BandAny.b1 7 6 (-30) (-28) [6,13,34,48] [41,20,27] [[427,421,401,406,396,391,0],[179,173,168,158,152,5,0],[43,37,31,22,0,7,1],[349,421,402,406,397,391,0]] [[41,333,339,350,361,368,0],[0,170,572,159,932,1094,1105],[359,353,380,0,398,410,415],[41,333,338,350,361,368,0]] [[0],[427,421,401,406,396,391,0],[606,600,595,589,579,574,564,559,549,543,396,391,0],[649,643,638,632,626,620,611,605,596,590,581,575,566,560,550,544,398,392,1],[998,1070,1064,1059,1053,1047,1041,1032,1026,1017,1011,1002,996,987,981,972,966,957,951,941,935,789,783,392,1]] [[0],[41,333,339,350,361,368,0],[41,333,613,905,973,1265,1427,1438,1444,1455,1466,1473,1105],[400,692,972,1264,1332,1624,1786,1797,1807,1818,1825,1837,1848,1854,1865,1876,1883,1888,1520],[441,733,1025,1305,1597,1665,1957,2119,2130,2140,2151,2158,2170,2181,2187,2198,2209,2216,2226,2237,2244,2251,2256,1888,1520]] 972 2187
private def b2_14 : BandAny := BandAny.b1 10 4 (-10) 0 [9] [19,29,39] [[400,256,144,64,16,0,16]] [[0,16,64,144,256,400,576]] [[0],[400,256,144,64,16,0,16]] [[0],[0,16,64,144,256,400,576]] 0 0
private def b2_15 : BandAny := BandAny.b1 14 6 (-6) (-14) [13] [41,27] [[216,96,24,0,24,96,216]] [[1152,840,576,360,192,72,0]] [[0],[216,96,24,0,24,96,216]] [[0],[1152,840,576,360,192,72,0]] 0 (-24)
private def b2_16 : BandAny := BandAny.b1 23 22 (-10) (-2) [22] [45] [[2200,1408,792,352,88,0,88]] [[88,0,88,352,792,1408,2200]] [[0],[2200,1408,792,352,88,0,88]] [[0],[88,0,88,352,792,1408,2200]] 0 0
private def b2_17 : BandAny := BandAny.b2 9 6 (-4) (-4) 40 8 26 [35,17,44] [(8,72),(10,28),(11,27),(19,35),(21,148),(27,0),(33,46),(36,64),(39,41),(40,107),(44,28),(46,12)] [(8,73),(10,29),(11,28),(19,36),(21,149),(27,0),(33,47),(36,64),(39,42),(40,108),(44,29),(46,13)]
private def b2_18 : BandAny := BandAny.b2 16 8 (-6) (-6) 63 15 31 [47] [(8,543),(10,224),(20,32),(21,447),(27,0),(28,351),(34,32),(36,159),(40,96),(44,95),(46,95)] [(8,543),(10,224),(20,32),(21,447),(27,0),(28,351),(34,32),(36,159),(40,96),(44,95),(46,95)]
private def b2_19 : BandAny := BandAny.b2 17 16 0 0 742 16 33 [] [(9,609),(10,673),(11,631),(15,596),(16,655),(19,631),(21,149),(22,641),(27,108),(29,591),(30,655),(33,626),(37,591),(39,613),(44,0)] [(9,129),(10,97),(11,151),(15,116),(19,151),(21,53),(22,65),(27,12),(29,111),(33,146),(37,111),(39,133),(44,0)]
private def b2_20 : BandAny := BandAny.b2 19 18 0 0 586 18 37 [] [(9,528),(10,576),(11,551),(15,516),(19,551),(21,132),(22,544),(27,91),(29,511),(33,545),(37,511),(39,533),(44,0)] [(8,113),(9,53),(10,5),(11,75),(15,41),(19,75),(21,41),(27,0),(29,35),(33,70),(36,72),(37,35),(39,58),(44,5)]
private def b2_21 : BandAny := BandAny.b3 8 4 (-6) (-4) 1848 7 15 31 [47,23,39] [(8,331),(10,0),(20,203),(21,337),(27,162),(28,321),(34,140),(36,301),(40,241),(44,321),(46,241)] [(8,128),(10,0),(20,613),(21,337),(27,571),(28,502),(34,603),(36,482),(40,476),(44,731),(46,667)] [(8,412),(10,0),(20,876),(21,589),(27,834),(28,754),(34,866),(36,745),(40,739),(44,994),(46,930)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),331,(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),944,(-1),613,(-1),(-1),(-1)],[(-1),668,(-1),337,(-1),(-1),(-1),902,(-1),571,(-1),(-1),(-1)],[(-1),833,(-1),502,(-1),(-1),950,934,(-1),603,(-1),(-1),775],[(-1),(-1),813,(-1),482,(-1),934,(-1),476,(-1),(-1),(-1),806],[839,(-1),(-1),1062,(-1),998,940,914,(-1),(-1),(-1),854,765],[(-1),819,(-1),(-1),(-1),813,924,872,934,(-1),870,812,(-1)],[(-1),803,1068,(-1),1004,797,(-1),904,893,(-1),829,844,(-1)],[(-1),(-1),1052,(-1),988,(-1),777,(-1),924,(-1),844,(-1),(-1)],[(-1),(-1),(-1),1032,(-1),968,(-1),972,(-1),908,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),988,(-1),(-1),(-1),(-1),(-1),(-1)]]
private def b2_22 : BandAny := BandAny.b3 13 12 0 0 872 12 25 38 [] [(10,601),(11,575),(16,551),(18,551),(19,575),(21,157),(22,568),(26,591),(27,115),(30,551),(32,551),(33,570),(39,557),(44,24),(46,0)] [(8,113),(9,54),(10,6),(11,76),(19,76),(21,42),(27,0),(33,71),(36,72),(37,36),(39,58),(40,100),(44,5)] [(8,227),(10,0),(20,140),(21,196),(27,179),(28,164),(34,141),(36,219),(40,255),(44,231),(46,207)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),714,688,629,677,(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),664,605,664,688,629,677,651,(-1),(-1),(-1)],[(-1),270,681,643,617,644,704,645,597,667,575,(-1),(-1)],[(-1),(-1),593,664,605,664,683,624,672,646,667,575,(-1)],[(-1),610,(-1),(-1),673,670,611,659,701,675,646,591,(-1)],[(-1),(-1),593,623,593,623,647,651,609,651,675,570,(-1)],[(-1),229,640,604,599,626,668,627,151,649,691,215,(-1)],[(-1),(-1),162,623,587,623,642,651,609,651,670,(-1),(-1)],[(-1),(-1),(-1),(-1),556,629,593,575,(-1),657,(-1),(-1),(-1)],[(-1),(-1),(-1),96,60,72,562,124,58,100,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),5,(-1),(-1),(-1),(-1),(-1),(-1)]]
private def bands2 : List BandAny := [b2_0,b2_1,b2_2,b2_3,b2_4,b2_5,b2_6,b2_7,b2_8,b2_9,b2_10,b2_11,b2_12,b2_13,b2_14,b2_15,b2_16,b2_17,b2_18,b2_19,b2_20,b2_21,b2_22]
private def menus2 : List (List Nat) := [[],[9],[10],[9,11],[12],[],[13],[9,11,21],[10,17],[9,12,14],[],[],[22],[9,13,15],[],[9,11,18,21],[19],[],[20],[],[],[],[16],[],[12],[9,22],[10,17],[],[],[],[],[9,11,18,21],[],[9,19],[12,13],[],[],[9,20],[10,22],[],[],[],[],[],[],[],[],[],[13]]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 4096 72860 rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - 4096 * (4 * (57192 + 1)) ≤ 72860)) = true := by rfl
private theorem ok_dm : checkDomMasks domL domMs = true := by rfl
private theorem ok_domL : domL.length = 49 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s2 : checkS2 pins 1 rows2 cols2 domL bands2 menus2 = true := by rfl
private theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < 1 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2
    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb
end C_45_38_eq46

namespace C_46_ne11
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(5,4),(11,35),(14,46),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(32,3),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,274877906944,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rows1 : List Int := [0,786432,(-3233108),468185,(-7119591),19824640,(-3681931),3455534,1554992,(-4069189),1307741,34291712,(-2179567),771538,23101440,5384380,(-3644198),34717696,(-2693926),35143680,31309824,21790720,(-793382),59277312,(-7119591),2998769,(-1728759),25722880,0,41959424,0,(-3032033),17842176,2293760,(-8911903),59867136,0,2719744,(-1977996),40255488,0,60456960,0,33439744,36421632,3500218,0,66355200,(-963181)]
private def cols1 : List Int := [0,0,0,0,0,0,0,0,10791595,5628649,4152599,5628649,10791595,0,0,5676311,1605632,802816,1605632,5676311,14950152,12765122,4224093,802816,0,802816,4244945,12964709,14899510,5771636,1605632,802816,1605632,5771636,15045477,0,10934582,5819299,4295587,5819299,10934582,0,0,0,15140802,13071950,0,0,0]
private def b1_0 : Band1 := { d := 3, rate := 8192, bX := (-34), bY := (-26), free := [2,8,26,38], frozen := [47,23,35,41,11,17,44,29,20,32,5,14], rX := [[669261,2283830,2176589,2212336,2176589,2140843,0],[0,1614569,1372284,1543075,1507328,1471581,1435834],[0,1614569,1372284,1543075,1276959,1471581,1435834],[334631,188665,0,227390,47663,155897,120150]], rY := [[199587,2105096,2105096,2105096,2105096,2084243,0],[24824,206537,11915,206537,0,206537,206537],[12909,194622,0,194622,0,194622,194622],[391230,391230,358462,391230,0,391230,292926]], pX := [[0],[669261,2283830,2176589,2212336,2176589,2140843,0],[669261,2283830,3898399,3791158,3826905,3791158,3755412,3719664,3683918,3648171,3612424,3576677,1435834],[669261,2283830,3898399,5512968,5405727,5441474,5405727,5369981,5334233,5298487,5262740,5226993,5191246,5155499,5119752,5084005,5048258,5012511,2871668],[1003892,2618461,4233030,5847599,5740358,5776105,5740358,5704612,5668865,5633118,5597371,5561624,5525878,5490131,5454384,5418637,5382890,5347143,5311396,5275649,5239902,5204155,5168408,5132661,2991818]], pY := [[0],[199587,2105096,2105096,2105096,2105096,2084243,0],[224411,2129920,2311633,2311633,2311633,2311633,2311633,2311633,2311633,2311633,2311633,2290780,206537],[237320,2142829,2324542,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2506255,2485402,401159],[628550,2534059,2715772,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2897485,2876632,2778328,694085]], mX := 5350122, mY := 2897485 }
private def b1_1 : Band1 := { d := 4, rate := 8192, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[438396,985026,1007368,870338,912043,830123,0],[0,546630,513862,536204,503436,525778,493010],[0,22342,568971,375342,558545,525777,548119],[478115,0,498967,305338,488541,455773,478115]], rY := [[199587,794376,864380,763098,864380,794376,0],[233348,325694,395698,494002,0,718910,820193],[1001906,1112126,1897068,1917921,0,1847916,2321563],[790404,900624,1685566,1718334,0,1946221,2110061]], pX := [[0],[438396,985026,1007368,870338,912043,830123,0],[438396,985026,1531656,1553998,1521230,1543572,1510804,1533146,1500378,1437821,1405053,1323133,493010],[438396,985026,1531656,1553998,2100627,2122969,2090201,2112543,2079775,2102117,2069349,2091691,2058923,2081265,2048497,1985940,1953172,1871252,1041129],[916511,1463141,2009771,2032113,2578742,2601084,2599594,2621936,2589168,2611510,2578742,2601084,2568316,2590658,2557890,2580232,2547464,2569806,2537038,2559380,2526612,2464055,2431287,2349367,1519244]], pY := [[0],[199587,794376,864380,763098,864380,794376,0],[432935,1027724,1120070,1190074,1288378,1358382,1513286,1614569,1684573,1583291,1684573,1614569,820193],[1434841,2029630,2330003,2924792,3017138,3087142,3185446,3349287,3441633,3511637,3609941,3679945,3834849,3936132,4006136,3904854,4006136,3936132,3141756],[2225245,2820034,3120407,3715196,4015569,4610358,4702704,4772708,4871013,5034853,5127199,5197203,5295508,5459348,5551694,5621698,5720002,5790006,5944910,6046193,6116197,6014915,6116197,6046193,5251817]], mX := 2557890, mY := 5164436 }
private def b1_2 : Band1 := { d := 5, rate := 16384, bX := (-26), bY := (-22), free := [4,9,24,34], frozen := [44,19,29,39,14], rX := [[0,6760137,6649918,6688644,6623108,6617150,4803987],[0,6760138,6649918,7621043,7731262,7665726,7659769],[0,6760137,6649918,6688643,6623107,6617150,4803987],[0,65536,119157,184693,178735,113199,107241]], rY := [[199586,1780394,1694006,1777415,1732732,1756563,0],[1852881,1787345,1420940,1114112,190650,214481,0],[199587,1777416,1694006,1777416,1694006,1756563,0],[1153831,1088295,1112126,1067443,0,1046590,1091274]], pX := [[0],[0,6760137,6649918,6688644,6623108,6617150,4803987],[0,6760138,13520275,13410056,14381180,14491399,14425863,14419906,14354370,14348413,14282877,14276919,12463756],[0,6760138,13520275,20280412,20170193,21141317,21251536,21186000,21180043,21114507,21108550,21043014,21037056,20971520,20965563,20900027,20894069,19080906,17267743],[0,6760138,13520275,20280412,20345948,21141317,21251536,21317072,21370693,21436229,21430271,21364736,21358778,21293243,21287285,21221749,21215791,21150256,21144298,21078762,21072804,21007268,21001310,19188147,17374984]], pY := [[0],[199586,1780394,1694006,1777415,1732732,1756563,0],[2052467,3633275,3567739,3630296,3585613,3609444,3543908,3177503,2870675,1947213,1971044,1756563,0],[2252054,3832862,5410691,5345155,5410691,5363029,5407712,5363029,5386860,5342176,5366007,5300471,4934066,4627238,3703776,3727607,3513126,1756563,0],[3405885,4986693,6564522,6498986,6564522,6516860,6561543,6516860,6540691,6496007,6519838,6454303,6498986,6454303,6478134,6433450,6457281,6391745,6025340,5718512,4795050,4818881,4604400,2847837,1091274]], mX := 21293243, mY := 6454303 }
private def b1_3 : Band1 := { d := 6, rate := 8192, bX := 0, bY := (-2), free := [], frozen := [47,23,35,41,11,17,29,5], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-32768) }
private def b1_4 : Band1 := { d := 7, rate := 24576, bX := (-30), bY := (-28), free := [6,13,34,48], frozen := [41,20,27], rX := [[0,4231044,4183381,4135719,4088056,4040394,2718751],[742741,695078,1451721,1356396,1356396,552091,0],[0,13597727,13511339,13502402,13454739,13407077,13359414],[963181,1512293,1464631,1416968,1369306,1321643,0]], rY := [[199587,1285896,1276959,1309727,1276959,1276959,0],[0,1548040,2634349,3408865,2620447,4486237,4519005],[32768,14895,0,32768,23832,56600,47663],[199587,1285896,1276959,1309727,1276959,1276959,0]], pX := [[0],[0,4231044,4183381,4135719,4088056,4040394,2718751],[742741,4973785,4926122,5682765,5635102,5587440,5539777,5492115,5444452,5396790,4592485,4040394,2718751],[742741,14340468,18571512,18523849,19280492,19232829,19185167,19137504,19089842,19042179,18994517,18946854,18899192,18851529,18803867,18756204,17951899,17399808,16078165],[1705922,15303649,19534693,20083805,20243673,20792785,20745123,20697460,20649798,20602135,20554473,20506810,20459148,20411485,20363823,20316160,20268498,20220835,20173173,20125510,20077847,19273542,18721451,17399808,16078165]], pY := [[0],[199587,1285896,1276959,1309727,1276959,1276959,0],[199587,1747627,2833936,3920245,4694761,4685824,5772133,5804901,5795964,5828732,5795964,5795964,4519005],[232355,1780395,2866704,3953013,4727529,4718592,5804901,5837669,5828732,5861500,5843627,5828733,5861501,5852564,5885332,5876395,5852564,5843627,4566668],[431942,1979982,3066291,4152600,5238909,6013425,6004488,7090797,7123565,7114628,7147396,7138459,7171227,7153354,7138460,7171228,7162291,7195059,7186122,7162291,7153354,7129523,7120586,5843627,4566668]], mX := 20316160, mY := 7138460 }
private def b1_5 : Band1 := { d := 8, rate := 16384, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[28300,150435,84899,65536,0,28300,0],[0,122135,150435,84899,65536,0,65536],[65536,122135,150435,84899,65536,0,65536]], rY := [[786432,589824,339596,327680,131072,196608,0],[589824,524288,458752,262144,65536,0,65536],[589824,524288,458752,262144,65536,0,65536]], pX := [[0],[28300,150435,84899,65536,0,28300,0],[28300,150435,272570,300870,235334,215971,150435,215971,150435,131072,65536,93836,65536],[93836,215971,338106,394705,423005,451305,385769,366406,338106,366406,300870,281507,215971,281507,215971,196608,131072,159372,131072]], pY := [[0],[786432,589824,339596,327680,131072,196608,0],[1376256,1310720,1245184,1048576,851968,786432,851968,655360,458752,393216,196608,262144,65536],[1966080,1900544,1835008,1769472,1703936,1507328,1441792,1376256,1310720,1114112,917504,851968,917504,720896,524288,458752,262144,327680,131072]], mX := 215971, mY := 851968 }
private def b1_6 : Band1 := { d := 9, rate := 24576, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[491520,196608,98304,0,98304,196608,98304],[0,3492274,3393970,3295666,3393970,3492274,3393970]], rY := [[479604,184692,86388,0,98304,184692,98304],[479604,184692,86388,0,86388,184692,98304]], pX := [[0],[491520,196608,98304,0,98304,196608,98304],[491520,3983794,3885490,3787186,3885490,3983794,3885490,3590578,3492274,3590578,3688882,3590578,3492274]], pY := [[0],[479604,184692,86388,0,98304,184692,98304],[959208,664296,565992,479604,577908,664296,577908,282996,184692,282996,369384,282996,196608]], mX := 3492274, mY := 184692 }
private def b1_7 : Band1 := { d := 10, rate := 16384, bX := (-10), bY := 0, free := [9], frozen := [19,29,39], rX := [[1638400,1048576,589824,262144,65536,0,65536]], rY := [[0,65536,262144,589824,1048576,1638400,2359296]], pX := [[0],[1638400,1048576,589824,262144,65536,0,65536]], pY := [[0],[0,65536,262144,589824,1048576,1638400,2359296]], mX := 0, mY := 0 }
private def b1_8 : Band1 := { d := 11, rate := 40960, bX := (-10), bY := (-6), free := [10], frozen := [43,21,32], rX := [[4096000,2621440,1474560,655360,163840,0,163840]], rY := [[1474560,655360,163840,0,163840,655360,1474560]], pX := [[0],[4096000,2621440,1474560,655360,163840,0,163840]], pY := [[0],[1474560,655360,163840,0,163840,655360,1474560]], mX := 0, mY := 0 }
private def b1_9 : Band1 := { d := 12, rate := 16384, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-65536), mY := 0 }
private def b1_10 : Band1 := { d := 13, rate := 49152, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[1907495,1956150,1797275,1748619,1797275,1813162,0],[0,301863,142988,92346,142988,158875,0],[0,5686737,5670850,5511975,5527862,5576518,5527862]], rY := [[199587,1777416,1663224,1641379,1561941,1756563,0],[216467,194622,0,1986,0,194622,16880],[334631,255193,0,119156,58585,255193,233348]], pX := [[0],[1907495,1956150,1797275,1748619,1797275,1813162,0],[1907495,2209358,2258013,2099138,2050483,2099138,2115025,1956150,1940263,1956150,1972037,1813162,0],[1907495,7594232,7896095,7944750,7928863,7769988,7785876,7834531,7785875,7627001,7675656,7691543,7642887,7516781,7532668,7548555,7499899,7341024,5527862]], pY := [[0],[199587,1777416,1663224,1641379,1561941,1756563,0],[416054,1993883,1972038,1857846,1836001,1973030,1972038,1857846,1836001,1756563,1951185,1773443,16880],[750685,2328514,2306669,2227231,2170632,2307661,2306669,2227231,2205386,2091194,2285816,2227231,2205386,2091194,2069349,2206378,2184533,2006791,250228]], mX := 7627001, mY := 2091194 }
private def b1_11 : Band1 := { d := 14, rate := 24576, bX := (-6), bY := (-14), free := [13], frozen := [41,27], rX := [[884736,393216,98304,0,98304,393216,884736]], rY := [[4718592,3440640,2359296,1474560,786432,294912,0]], pX := [[0],[884736,393216,98304,0,98304,393216,884736]], pY := [[0],[4718592,3440640,2359296,1474560,786432,294912,0]], mX := 0, mY := (-98304) }
private def b1_12 : Band1 := { d := 15, rate := 32768, bX := (-2), bY := 2, free := [], frozen := [44,29,14], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-131072), mY := (-131072) }
private def b1_13 : Band1 := { d := 16, rate := 32768, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[1179648,524288,131072,0,131072,0,131072],[0,9094113,8700897,8569825,8700897,8569825,8700897]], rY := [[1179648,524288,131072,0,131072,312785,184692],[1307741,652381,259165,128093,0,131072,312785]], pX := [[0],[1179648,524288,131072,0,131072,0,131072],[1179648,10273761,9880545,9749473,9880545,9749473,9880545,9225185,8831969,8700897,8831969,8700897,8831969]], pY := [[0],[1179648,524288,131072,0,131072,312785,184692],[2487389,1832029,1438813,1307741,1438813,1620526,1492433,837073,443857,312785,443857,625570,497477]], mX := 8700897, mY := 312785 }
private def b1_14 : Band1 := { d := 17, rate := 65536, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[2506256,2331493,2498312,2623426,2402987,2140843,0],[117170,482583,220439,0,125114,291933,117170]], rY := [[199587,2105095,2319577,2516185,2319577,2105095,0],[423998,411090,196608,0,196608,411090,224411]], pX := [[0],[2506256,2331493,2498312,2623426,2402987,2140843,0],[2623426,2988839,2814076,2980895,3106009,2885570,2623426,2790245,2915359,2740596,2520157,2258013,117170]], pY := [[0],[199587,2105095,2319577,2516185,2319577,2105095,0],[623585,2529093,2743575,2940183,2927275,2730667,2516185,2730667,2927275,2740596,2543988,2329506,224411]], mX := 2623426, mY := 2516185 }
private def b1_15 : Band1 := { d := 18, rate := 24576, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-98304) }
private def b1_16 : Band1 := { d := 19, rate := 73728, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[1981968,2003813,2203400,2262978,2108075,1813163,0],[281010,449815,154903,0,59578,259165,281010]], rY := [[199587,1777415,2024665,2155737,2024665,1777415,0],[587838,378322,131072,0,131072,378322,388251]], pX := [[0],[1981968,2003813,2203400,2262978,2108075,1813163,0],[2262978,2431783,2484410,2653215,2712793,2557890,2262978,2462565,2522143,2543988,2389085,2094173,281010]], pY := [[0],[199587,1777415,2024665,2155737,2024665,1777415,0],[787425,2365253,2612503,2743575,2612503,2402987,2155737,2402987,2534059,2543988,2412916,2165666,388251]], mX := 2262978, mY := 2155737 }
private def b1_17 : Band1 := { d := 21, rate := 49152, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-196608) }
private def b1_18 : Band1 := { d := 22, rate := 40960, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-163840), mY := 0 }
private def b1_19 : Band1 := { d := 23, rate := 90112, bX := (-12), bY := (-12), free := [22,45], frozen := [], rX := [[1085316,1300790,1613576,1542082,1518251,1157803,0],[528260,455773,95325,71494,0,312786,528260]], rY := [[199587,1122056,1482504,1434841,1482504,1122056,0],[915518,587838,0,151924,0,587838,948286]], pX := [[0],[1085316,1300790,1613576,1542082,1518251,1157803,0],[1613576,1829050,2141836,2070342,2046511,1974024,1613576,1926362,2141836,2070342,2046511,1686063,528260]], pY := [[0],[199587,1122056,1482504,1434841,1482504,1122056,0],[1115105,2037574,2398022,2350359,2398022,2070342,1709894,2070342,2430790,2383127,2430790,2070342,948286]], mX := 1613576, mY := 1709894 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18,b1_19]
private def menus1 : List (List (Nat × Nat)) := [[],[],[(0,0)],[(1,0)],[(2,0)],[],[(4,0)],[(1,1),(5,0)],[(0,1),(6,0)],[(2,1),(7,0)],[(8,0)],[],[(10,0)],[(4,1),(11,0)],[],[(1,2),(5,1),(13,0)],[(14,0)],[],[(16,0)],[],[],[],[(19,0)],[],[(2,2)],[(10,1)],[(0,2),(6,1)],[],[],[],[],[(1,3),(5,2),(13,1)],[],[(14,1)],[(2,3),(4,2)],[],[],[(16,1)],[(0,3),(10,2)],[],[],[],[],[],[],[(19,1)],[],[],[(4,3)]]
private def domMs : List Nat := [7575371776,5369036800,35464826651648,36155779747328,35602265902592,16,36155779747328,54512130726144,37039934839552,53945060823296,687194767360,34359738368,36013508660224,54443411249152,70368744177664,54512130726144,36161148456448,8796093022208,36155779747328,140737488355328,32,16384,36155779747328,281474976710656,36152021978624,37039934282496,37049061645056,4,7575371776,8192,7575371776,54512130726144,8,36155712638464,54494816639232,64,7575371776,37049061645056,54512130726144,2,7575371776,4398046511104,7575371776,2199023255552,128,54631986109184,7575371776,1,36155779747328]
private def domL : List (List Nat) := [[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,16,18,21,22,26,27,30,32,38,45],[9,10,11,15,19,21,22,26,27,29,33,37,38,39,45],[9,10,11,15,16,19,21,22,26,27,30,32,37,38,45],[4],[9,10,11,15,19,21,22,26,27,29,33,37,38,39,45],[8,11,12,20,21,27,28,34,36,39,40,44,45],[8,9,11,12,15,19,21,27,36,37,39,40,45],[8,12,20,21,28,36,40,44,45],[37,39],[35],[10,11,18,21,22,26,27,32,38,39,45],[11,12,20,21,27,28,34,39,40,44,45],[46],[8,11,12,20,21,27,28,34,36,39,40,44,45],[9,10,11,15,19,21,22,26,27,29,30,32,33,37,38,39,45],[43],[9,10,11,15,19,21,22,26,27,29,33,37,38,39,45],[47],[5],[14],[9,10,11,15,19,21,22,26,27,29,33,37,38,39,45],[48],[9,10,11,15,16,18,19,21,22,26,27,30,32,37,38,39,45],[8,9,11,12,21,27,36,37,39,40,45],[8,9,11,12,15,19,21,27,29,33,36,37,39,40,45],[2],[16,17,18,23,24,25,30,31,32],[13],[16,17,18,23,24,25,30,31,32],[8,11,12,20,21,27,28,34,36,39,40,44,45],[3],[9,10,11,15,19,21,22,27,29,33,37,38,39,45],[8,11,12,20,21,28,36,39,40,44,45],[6],[16,17,18,23,24,25,30,31,32],[8,9,11,12,15,19,21,27,29,33,36,37,39,40,45],[8,11,12,20,21,27,28,34,36,39,40,44,45],[1],[16,17,18,23,24,25,30,31,32],[42],[16,17,18,23,24,25,30,31,32],[41],[7],[8,9,11,12,21,36,37,39,40,44,45],[16,17,18,23,24,25,30,31,32],[0],[9,10,11,15,19,21,22,26,27,29,33,37,38,39,45]]
private def rows2 : List Int := [1386,1578,671,1572,895,4840,1229,2293,1977,1817,1698,8372,1282,1663,5640,2776,1138,8476,1282,8580,7644,5320,1570,14472,895,2139,1954,6280,1386,10244,1386,2544,4356,2002,2291,14616,1386,2139,2283,9828,1386,14760,1386,8164,8892,2299,1386,16200,1229]
private def cols2 : List Int := [0,0,0,0,0,0,0,0,1252,0,(-369),0,1243,0,0,15,(-994),(-1190),(-994),6,2211,1735,(-352),(-1190),(-1386),(-1190),(-344),1726,2249,36,(-994),(-1190),(-994),27,2232,0,1287,42,(-333),42,1279,0,0,0,2286,1778,0,0,0]
private def b2_0 : BandAny := BandAny.b0 6 2 0 (-2) [5,11,17,23,29,35,41,47]
private def b2_1 : BandAny := BandAny.b0 12 4 (-2) 0 [11,23,35,47]
private def b2_2 : BandAny := BandAny.b0 15 8 (-2) 2 [14,29,44]
private def b2_3 : BandAny := BandAny.b0 18 6 0 2 [17,35]
private def b2_4 : BandAny := BandAny.b0 20 8 0 0 [19,39]
private def b2_5 : BandAny := BandAny.b0 21 12 0 (-2) [20,41]
private def b2_6 : BandAny := BandAny.b0 22 10 2 0 [21,43]
private def b2_7 : BandAny := BandAny.b0 24 8 0 0 [23,47]
private def b2_8 : BandAny := BandAny.b1 2 1 (-70) (-70) [1,3,7,9,13,15,25,31,33,37,45] [47,23,35,41,11,17,19,29,39,27,43,21,5] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0
private def b2_9 : BandAny := BandAny.b1 3 2 (-34) (-26) [2,8,26,38] [47,23,35,41,11,17,44,29,20,32,5,14] [[536,528,503,511,503,492,0],[56,50,39,31,20,12,0],[76,71,0,52,40,32,21],[62,47,39,31,19,11,0]] [[0,467,469,467,469,459,9],[0,191,128,176,178,176,178],[0,191,128,177,63,177,178],[18,10,2,6,4,6,0]] [[0],[536,528,503,511,503,492,0],[592,586,578,567,561,553,542,534,523,515,504,492,0],[668,663,657,649,638,632,624,613,605,594,586,575,567,556,547,536,525,513,21],[730,725,719,711,700,694,686,675,667,656,648,637,629,618,609,598,587,578,567,558,547,536,525,513,21]] [[0],[0,467,469,467,469,459,9],[0,467,658,660,658,660,650,645,647,645,647,637,187],[0,467,658,849,851,849,851,841,837,838,837,838,828,824,825,824,825,815,365],[18,485,676,867,869,867,869,861,855,857,855,857,851,843,844,843,844,838,830,831,830,831,825,815,365]] 579 843
private def b2_10 : BandAny := BandAny.b1 4 2 (-28) (-20) [3,7,15,31] [47,23,35,11,19,39,27,43] [[220,213,206,185,185,171,0],[45,38,30,23,15,8,0],[55,48,41,0,26,18,12],[45,37,30,22,15,7,0]] [[0,147,155,142,155,156,9],[14,22,0,54,78,102,110],[0,24,48,56,64,88,128],[0,24,48,56,64,88,128]] [[0],[220,213,206,185,185,171,0],[265,258,251,244,236,229,221,214,206,193,185,171,0],[320,313,306,299,292,285,277,270,263,256,248,241,233,226,218,205,197,183,12],[365,358,351,344,337,330,322,315,308,301,293,286,278,271,263,256,248,241,233,226,218,205,197,183,12]] [[0],[0,147,155,142,155,156,9],[14,161,169,177,201,225,249,257,265,257,265,266,119],[14,161,185,209,217,225,249,289,297,305,329,353,377,385,393,385,393,394,247],[14,161,185,209,233,257,265,289,313,337,345,353,377,417,425,433,457,481,505,513,521,513,521,522,375]] 263 345
private def b2_11 : BandAny := BandAny.b1 5 4 (-26) (-22) [4,9,24,34] [44,19,29,39,14] [[194,447,420,430,414,411,0],[27,0,253,202,236,220,217],[195,447,421,431,415,412,0],[0,16,49,33,32,16,15]] [[0,388,372,388,372,379,9],[683,660,601,528,277,285,0],[0,387,365,387,365,379,9],[309,293,301,285,0,276,292]] [[0],[194,447,420,430,414,411,0],[221,474,447,700,673,683,667,666,650,647,631,628,217],[416,669,921,895,1147,1121,1131,1115,1114,1098,1097,1081,1078,1062,1059,1043,1040,629,217],[416,669,921,937,1147,1163,1196,1180,1180,1164,1163,1147,1146,1130,1129,1113,1112,1096,1093,1077,1074,1058,1055,644,232]] [[0],[0,388,372,388,372,379,9],[683,1071,1055,1071,1055,1062,1039,980,907,657,664,379,9],[683,1071,1458,1442,1458,1442,1458,1442,1450,1434,1441,1418,1359,1286,1036,1043,758,388,18],[992,1380,1767,1751,1767,1751,1767,1751,1759,1743,1751,1735,1750,1734,1742,1726,1733,1710,1651,1578,1328,1335,1050,680,310]] 1130 1735
private def b2_12 : BandAny := BandAny.b1 7 6 (-30) (-28) [6,13,34,48] [41,20,27] [[114,333,310,312,289,291,0],[40,42,261,238,240,0,3],[0,219,221,198,193,177,179],[331,334,311,313,290,292,0]] [[0,267,258,269,260,275,9],[0,268,577,768,667,1146,1161],[7,0,9,24,15,26,17],[0,267,258,269,260,275,9]] [[0],[114,333,310,312,289,291,0],[154,373,375,594,571,573,550,552,529,531,292,294,3],[154,373,592,594,813,815,792,794,771,773,750,752,729,731,708,710,471,473,182],[485,704,923,926,1144,1147,1149,1126,1128,1105,1107,1084,1086,1063,1065,1042,1044,1021,1023,1000,1002,763,765,474,182]] [[0],[0,267,258,269,260,275,9],[0,268,577,844,1035,1146,1413,1428,1419,1430,1421,1436,1170],[7,275,584,851,1042,1153,1420,1435,1428,1437,1452,1443,1454,1445,1460,1451,1462,1453,1187],[7,275,584,851,1118,1309,1420,1687,1702,1695,1704,1719,1710,1721,1712,1727,1718,1729,1720,1735,1726,1737,1728,1462,1196]] 1042 1712
private def b2_13 : BandAny := BandAny.b1 10 4 (-10) 0 [9] [19,29,39] [[400,256,144,64,16,0,16]] [[0,16,64,144,256,400,576]] [[0],[400,256,144,64,16,0,16]] [[0],[0,16,64,144,256,400,576]] 0 0
private def b2_14 : BandAny := BandAny.b1 11 10 (-10) (-6) [10] [43,21,32] [[1000,640,360,160,40,0,40]] [[360,160,40,0,40,160,360]] [[0],[1000,640,360,160,40,0,40]] [[0],[360,160,40,0,40,160,360]] 0 0
private def b2_15 : BandAny := BandAny.b1 14 6 (-6) (-14) [13] [41,27] [[216,96,24,0,24,96,216]] [[1152,840,576,360,192,72,0]] [[0],[216,96,24,0,24,96,216]] [[0],[1152,840,576,360,192,72,0]] 0 (-24)
private def b2_16 : BandAny := BandAny.b2 9 6 (-4) (-4) 149 8 26 [35,17,44] [(8,84),(9,66),(11,16),(12,106),(15,0),(19,23),(21,254),(27,85),(36,87),(37,63),(39,13),(40,109),(45,65)] [(8,85),(9,67),(11,132),(12,108),(15,61),(19,84),(21,256),(27,86),(29,0),(33,22),(36,88),(37,64),(39,129),(40,111),(45,67)]
private def b2_17 : BandAny := BandAny.b2 16 8 (-6) (-6) 98 15 31 [47] [(8,272),(11,0),(12,224),(20,96),(21,418),(27,64),(28,322),(34,96),(36,130),(39,0),(40,130),(44,66),(45,34)] [(8,544),(11,256),(12,224),(20,96),(21,418),(27,64),(28,322),(34,96),(36,130),(39,0),(40,130),(44,66),(45,34)]
private def b2_18 : BandAny := BandAny.b2 17 16 0 0 539 16 33 [] [(9,483),(10,528),(11,483),(15,468),(19,477),(21,44),(22,511),(26,503),(27,53),(29,447),(30,505),(32,505),(33,456),(37,441),(38,492),(39,441),(45,0)] [(9,98),(10,47),(11,98),(15,83),(19,92),(21,43),(22,30),(27,52),(29,62),(33,71),(37,56),(38,11),(39,56),(45,0)]
private def b2_19 : BandAny := BandAny.b2 19 18 0 0 418 18 37 [] [(9,418),(10,447),(11,418),(15,403),(19,412),(21,43),(22,430),(26,422),(27,52),(29,382),(33,391),(37,376),(38,411),(39,376),(45,0)] [(8,98),(9,42),(11,42),(12,107),(15,27),(19,36),(21,51),(27,60),(29,6),(33,15),(36,63),(37,0),(39,0),(40,71),(45,7)]
private def b2_20 : BandAny := BandAny.b2 23 22 0 0 369 22 45 [] [(9,290),(10,287),(11,290),(15,275),(19,284),(21,43),(22,270),(26,262),(27,52),(29,254),(33,263),(37,248),(38,251),(39,248),(45,0)] [(8,194),(9,42),(11,42),(12,203),(21,179),(36,158),(37,0),(39,0),(40,167),(44,96),(45,135)]
private def b2_21 : BandAny := BandAny.b3 8 4 (-6) (-4) 1588 7 15 31 [47,23,39] [(8,268),(11,12),(12,197),(20,197),(21,292),(27,205),(28,270),(34,191),(36,262),(39,0),(40,192),(44,262),(45,231)] [(8,268),(11,12),(12,261),(20,548),(21,292),(27,526),(28,427),(34,542),(36,420),(39,0),(40,349),(44,613),(45,564)] [(8,240),(11,0),(12,505),(20,792),(21,502),(27,737),(28,671),(34,786),(36,649),(39,244),(40,593),(44,857),(45,808)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),280,529,(-1),(-1),273,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),816,(-1),(-1),560,745,(-1)],[(-1),560,(-1),(-1),304,553,(-1),794,(-1),(-1),538,723,(-1)],[(-1),695,(-1),(-1),439,624,840,810,(-1),(-1),554,739,753],[(-1),(-1),688,(-1),(-1),432,818,(-1),12,361,546,(-1),739],[719,(-1),(-1),881,832,(-1),834,810,761,(-1),548,740,747],[(-1),712,(-1),(-1),292,641,812,788,810,779,526,718,(-1)],[(-1),690,905,856,427,619,(-1),804,818,769,542,734,(-1)],[(-1),(-1),883,834,(-1),420,612,(-1),804,773,(-1),(-1),(-1)],[(-1),(-1),(-1),875,826,(-1),613,805,756,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),844,(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def b2_22 : BandAny := BandAny.b3 13 12 0 0 635 12 25 38 [] [(10,447),(11,418),(18,392),(21,43),(22,430),(26,422),(27,52),(32,392),(38,411),(39,376),(45,0)] [(8,98),(9,42),(11,42),(12,107),(21,50),(27,59),(36,62),(37,0),(39,0),(40,71),(45,7)] [(8,153),(11,7),(12,167),(20,149),(21,146),(27,174),(28,111),(34,147),(36,153),(39,0),(40,166),(44,110),(45,146)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),545,516,460,489,554,525,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),490,434,(-1),434,499,(-1),(-1),(-1)],[(-1),141,528,497,468,472,537,464,94,506,529,159,(-1)],[(-1),(-1),(-1),(-1),442,490,434,(-1),434,499,451,(-1),(-1)],[(-1),480,(-1),(-1),509,480,418,489,518,489,(-1),481,(-1)],[(-1),(-1),(-1),(-1),442,454,454,425,392,463,451,(-1),(-1)],[(-1),105,492,461,426,430,501,422,52,470,493,123,(-1)],[(-1),(-1),(-1),50,437,454,392,(-1),429,463,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),473,438,376,411,482,447,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),62,0,418,383,71,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def bands2 : List BandAny := [b2_0,b2_1,b2_2,b2_3,b2_4,b2_5,b2_6,b2_7,b2_8,b2_9,b2_10,b2_11,b2_12,b2_13,b2_14,b2_15,b2_16,b2_17,b2_18,b2_19,b2_20,b2_21,b2_22]
private def menus2 : List (List Nat) := [[],[8],[9],[8,10],[11],[],[12],[8,10,21],[9,16],[8,11,13],[14],[],[22],[8,12,15],[],[8,10,17,21],[18],[],[19],[],[],[],[20],[],[11],[8,22],[9,16],[],[],[],[],[8,10,17,21],[],[8,18],[11,12],[],[],[8,19],[9,22],[],[],[],[],[],[],[8,20],[],[],[12]]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 4096 66545 rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - 4096 * (4 * (57192 + 1)) ≤ 66545)) = true := by rfl
private theorem ok_dm : checkDomMasks domL domMs = true := by rfl
private theorem ok_domL : domL.length = 49 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s2 : checkS2 pins 1 rows2 cols2 domL bands2 menus2 = true := by rfl
private theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < 1 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2
    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb
end C_46_ne11

namespace C_46_38_eq10
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(5,4),(9,28),(10,38),(11,35),(14,46),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(32,3),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rows1 : List Int := [12978469,13764901,10071480,13736814,10942172,19824640,(-2083109),(-3356378),(-3122322),20480000,5832704,34291712,11059200,(-1380936),23101440,18497536,9626770,34717696,10577044,35143680,31309824,21790720,12477588,59277312,10942173,15932270,15707575,25722880,12978469,41959424,12978469,(-42542226),17842176,15202012,(-19569517),59867136,12978469,15496924,(-753663),40255488,12978469,60456960,12978469,33439744,36421632,16587630,12978469,66355200,12318427]
private def cols1 : List Int := [0,0,0,0,0,0,0,0,(-2193115),(-7311945),(-8774802),(-7354075),(-2291419),0,0,(-7255771),(-11372837),(-12175653),(-11372837),(-7354075),1842030,(-163840),(-8718629),(-12175653),(-12978469),(-12175653),(-8718629),(-210651),0,(-7199598),(-11372837),(-12175653),(-11372837),(-7297902),1898203,0,(-2080768),(-7199598),0,(-7241728),(-2179072),0,0,0,2080768,0,0,0,0]
private def b1_0 : Band1 := { d := 3, rate := 8192, bX := (-34), bY := (-26), free := [2,8,26,38], frozen := [47,23,35,41,11,17,44,29,20,32,5,14], rX := [[1764791,2139282,2106514,2036297,2003529,1853733,0],[70218,444709,149797,341724,0,238739,168522],[70218,444709,149797,341724,0,238739,168522],[140434,416621,0,313636,37449,210651,140434]], rY := [[0,1919268,1952036,1872457,1952036,1919268,46811],[0,299593,60855,299593,93623,299593,332361],[0,299593,60855,299593,93623,299593,332361],[458752,491520,220013,491520,0,491520,407259]], pX := [[0],[1764791,2139282,2106514,2036297,2003529,1853733,0],[1835009,2209500,2583991,2551223,2481006,2448238,2378021,2345253,2275036,2242268,2172051,2022255,168522],[1905227,2279718,2654209,3028700,2995932,2925715,2892947,2822730,2789962,2719745,2686977,2616760,2583992,2513775,2481007,2410790,2340573,2190777,337044],[2045661,2420152,2794643,3169134,3445321,3412553,3342336,3309568,3239351,3206583,3136366,3103598,3033381,3000613,2930396,2897628,2827411,2794643,2724426,2691658,2621441,2551224,2481007,2331211,477478]], pY := [[0],[0,1919268,1952036,1872457,1952036,1919268,46811],[0,1919268,2218861,2251629,2218861,2251629,2218861,2251629,2284397,2251629,2284397,2251629,379172],[0,1919268,2218861,2518454,2551222,2518454,2551222,2518454,2551222,2583990,2551222,2583990,2551222,2583990,2616758,2583990,2616758,2583990,711533],[458752,2378020,2677613,2977206,3009974,3042742,3009974,3042742,3009974,3042742,3075510,3042742,3075510,3042742,3075510,3108278,3075510,3108278,3075510,3108278,3075510,3108278,3075510,2991249,1118792]], mX := 2794643, mY := 3042742 }
private def b1_1 : Band1 := { d := 4, rate := 8192, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[374491,828562,828562,730258,795794,730258,0],[0,454071,454071,454071,421303,355767,421303],[0,0,454071,346405,421303,421303,421303],[0,61170834,61652992,61526601,61620224,61620224,61620224]], rY := [[0,636635,692809,566418,734939,734939,46811],[0,229376,285550,383854,440027,720896,833243],[1100069,1114112,1966080,2022254,0,1961399,2513774],[645998,851968,1680530,1713298,0,1998848,2228224]], pX := [[0],[374491,828562,828562,730258,795794,730258,0],[374491,828562,1282633,1282633,1282633,1282633,1249865,1249865,1249865,1151561,1217097,1151561,421303],[374491,828562,1282633,1282633,1736704,1736704,1736704,1736704,1703936,1703936,1703936,1703936,1671168,1671168,1671168,1638400,1638400,1572864,842606],[374491,61545325,62027483,62481554,62935625,62935625,63389696,63389696,63389696,63389696,63356928,63356928,63356928,63356928,63324160,63324160,63324160,63324160,63291392,63291392,63291392,63258624,63258624,63193088,62462830]], pY := [[0],[0,636635,692809,566418,734939,734939,46811],[0,636635,866011,922185,1020489,1076663,1357531,1469878,1526052,1455835,1568182,1568182,880054],[1100069,1736704,1966080,2602715,2832091,2888265,2986569,3150409,3379785,3435959,3534263,3590437,3871305,3983652,4039826,3969609,4081956,4081956,3393828],[1746067,2382702,2780599,3417234,3646610,4283245,4512621,4568795,4667099,4830939,5060315,5116489,5214793,5378633,5608009,5664183,5762487,5870153,6099529,6211876,6268050,6197833,6310180,6310180,5622052]], mX := 63324160, mY := 5083721 }
private def b1_2 : Band1 := { d := 5, rate := 16384, bX := (-18), bY := (-22), free := [4,24,34], frozen := [44,19,29,39,14,9], rX := [[1839689,1811602,1783515,1755428,1727341,1699254,0],[1811602,1811602,1783515,1755428,1727341,1699255,0],[0,36517595,36583131,36555045,36526958,36498871,36470784]], rY := [[0,1591589,1521372,1591589,1563502,1591589,46812],[0,1591588,1521371,1591588,1563501,1591588,46811],[1217097,1151561,1179648,1151561,0,1151561,1179648]], pX := [[0],[1839689,1811602,1783515,1755428,1727341,1699254,0],[3651291,3651291,3623204,3595117,3567030,3538944,3510857,3482770,3454683,3426596,3398509,1699255,0],[3651291,40168886,40234422,40234422,40206336,40178249,40150162,40122075,40093989,40065902,40037815,40009728,39981641,39953554,39925467,39897380,39869293,38170039,36470784]], pY := [[0],[0,1591589,1521372,1591589,1563502,1591589,46812],[0,1591589,3183177,3112960,3183177,3155090,3183177,3155090,3183177,3155090,3183177,1638400,93623],[1217097,2808686,4400274,4334738,4400274,4372187,4400274,4372187,4400274,4372187,4400274,4334738,4362825,4334738,4362825,4334738,4362825,2818048,1273271]], mX := 40065902, mY := 4334738 }
private def b1_3 : Band1 := { d := 6, rate := 8192, bX := 0, bY := (-2), free := [], frozen := [47,23,35,41,11,17,29,5], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-32768) }
private def b1_4 : Band1 := { d := 7, rate := 24576, bX := (-30), bY := (-28), free := [6,13,34,48], frozen := [41,20,27], rX := [[0,15721618,15693531,15665445,15637358,15609271,14401536],[0,15721618,16465920,16437833,16409746,15609271,15066258],[0,744301,631954,688128,631954,631954,603867],[0,1320082,1291995,1263909,1235822,1207735,0]], rY := [[0,1100069,1128156,1100069,1170286,1198373,46812],[0,1680530,2780598,3567030,2729106,4695186,4765403],[0,14043,42130,70217,84260,112347,140434],[0,1100069,1128156,1100069,1170286,1198373,117029]], pX := [[0],[0,15721618,15693531,15665445,15637358,15609271,14401536],[0,15721618,31443236,32187538,32159451,32131365,32103278,32075191,32047104,32019017,31218542,30675529,29467794],[0,15721618,31443236,32187538,32931839,32903752,32875666,32847579,32819493,32791406,32763319,32735232,32707145,32679058,32650971,32622884,31822409,31279396,30071661],[0,15721618,31443236,32763318,33507620,34251921,34223834,34195748,34167661,34139575,34111488,34083402,34055315,34027228,33999141,33971054,33942967,33914880,33886793,33858706,33830619,33030144,32487131,31279396,30071661]], pY := [[0],[0,1100069,1128156,1100069,1170286,1198373,46812],[0,1680530,2780599,3880667,4667099,4695186,5795255,5865472,5893559,5865472,5935689,5963776,4812215],[0,1680530,2780599,3880667,4667099,4695186,5795255,5865472,5893559,5907602,5935689,5963776,5977819,6005906,6033993,6048036,6076123,6104210,4952649],[0,1680530,2780599,3880668,4980736,5767168,5795255,6895324,6965541,6993628,7021715,7035758,7063845,7091932,7105975,7134062,7162149,7176192,7204279,7232366,7246409,7274496,7302583,6221239,5069678]], mX := 33971054, mY := 7105975 }
private def b1_5 : Band1 := { d := 8, rate := 16384, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[0,19728677,19644416,19714633,19621010,19714633,19658459],[4681,14044,84261,0,60855,4681,70217],[65536,14043,79579,14043,56174,0,65536]], rY := [[1193691,997083,734939,734939,0,603867,407259],[421303,524288,458752,238738,65536,0,65536],[589824,524288,458752,262144,65536,0,65536]], pX := [[0],[0,19728677,19644416,19714633,19621010,19714633,19658459],[4681,19733358,19742721,19812938,19728677,19798894,19733358,19798894,19742720,19784850,19719314,19784850,19728676],[70217,19798894,19808257,19878474,19826981,19892517,19826981,19878473,19812938,19878474,19822299,19864430,19798894,19864430,19808256,19850386,19784850,19850386,19794212]], pY := [[0],[1193691,997083,734939,734939,0,603867,407259],[1614994,1717979,1652443,1455835,1259227,1193691,1259227,1062619,866011,800475,603867,669403,472795],[2204818,2307803,2242267,2176731,2111195,1914587,1849051,1783515,1717979,1521371,1324763,1259227,1324763,1128155,931547,866011,669403,734939,538331]], mX := 19798894, mY := 1259227 }
private def b1_6 : Band1 := { d := 9, rate := 24576, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[0,18932882,18834578,18829897,18928201,19026505,19021824],[397897,102985,4681,0,98304,196608,191927]], rY := [[482158,187246,88942,0,98304,285550,196608],[482158,187246,88942,0,98304,285550,196608]], pX := [[0],[0,18932882,18834578,18829897,18928201,19026505,19021824],[397897,19330779,19232475,19227794,19326098,19424402,19419721,19124809,19026505,19124809,19223113,19218432,19213751]], pY := [[0],[482158,187246,88942,0,98304,285550,196608],[964316,669404,571100,482158,580462,767708,678766,383854,285550,383854,571100,482158,393216]], mX := 19026505, mY := 285550 }
private def b1_7 : Band1 := { d := 10, rate := 16384, bX := (-2), bY := 0, free := [], frozen := [19,29,39,9], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-65536), mY := 0 }
private def b1_8 : Band1 := { d := 12, rate := 16384, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-65536), mY := 0 }
private def b1_9 : Band1 := { d := 13, rate := 49152, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[1727342,1811602,1614994,1638400,1614994,1661806,0],[304275,351086,154478,177884,0,238739,60855],[0,17271077,17467685,17289801,17374062,17350656,17374062]], rY := [[0,1591589,1483923,1474560,1483923,1643082,46812],[126391,196608,88942,79580,0,294912,187246],[107666,117028,107666,0,18724,215332,205970]], pX := [[0],[1727342,1811602,1614994,1638400,1614994,1661806,0],[2031617,2115877,2162688,1966080,1989486,1966081,2050341,1872457,1877139,1853733,1900545,1722661,60855],[2031617,19302694,19499302,19583562,19630373,19489939,19536750,19513344,19536750,19340143,19424403,19400997,19424403,19246519,19274607,19251201,19274607,19096723,17434917]], pY := [[0],[0,1591589,1483923,1474560,1483923,1643082,46812],[126391,1717980,1788197,1680531,1671169,1769473,1886501,1778835,1769472,1778835,1937994,1830328,234058],[234057,1825646,1895863,1905225,1895863,1877139,1994167,2003529,1994167,1886501,2045660,2101833,2092471,1984805,1994167,2153326,2143964,2036298,440028]], mX := 19340143, mY := 1886501 }
private def b1_10 : Band1 := { d := 14, rate := 24576, bX := (-6), bY := (-14), free := [13], frozen := [41,27], rX := [[884736,393216,98304,0,98304,393216,884736]], rY := [[4718592,3440640,2359296,1474560,786432,294912,0]], pX := [[0],[884736,393216,98304,0,98304,393216,884736]], pY := [[0],[4718592,3440640,2359296,1474560,786432,294912,0]], mX := 0, mY := (-98304) }
private def b1_11 : Band1 := { d := 15, rate := 32768, bX := (-2), bY := 2, free := [], frozen := [44,29,14], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-131072), mY := (-131072) }
private def b1_12 : Band1 := { d := 16, rate := 32768, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[0,524288,131072,0,131072,0,131072],[131072,524288,131072,0,131072,0,131072]], rY := [[1179648,524288,131072,0,131072,299593,168521],[1310720,655360,262144,131072,0,131072,299593]], pX := [[0],[0,524288,131072,0,131072,0,131072],[131072,655360,1048576,655360,524288,655360,524288,655360,262144,131072,262144,131072,262144]], pY := [[0],[1179648,524288,131072,0,131072,299593,168521],[2490368,1835008,1441792,1310720,1441792,1610313,1479241,823881,430665,299593,430665,599186,468114]], mX := 131072, mY := 299593 }
private def b1_13 : Band1 := { d := 17, rate := 65536, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[2200137,2139282,2345252,2481006,2289079,2026935,0],[280869,454071,191927,0,135754,341724,280869]], rY := [[0,1919269,2181413,2317166,2223543,2017573,46812],[444708,463433,257463,0,299593,561737,491520]], pX := [[0],[2200137,2139282,2345252,2481006,2289079,2026935,0],[2481006,2654208,2626121,2799323,2935077,2743150,2481006,2686976,2822730,2761875,2569948,2307804,280869]], pY := [[0],[0,1919269,2181413,2317166,2223543,2017573,46812],[444708,2363977,2626121,2761874,2780599,2686976,2481006,2743150,2878903,2808686,2715063,2509093,538332]], mX := 2481006, mY := 2481006 }
private def b1_14 : Band1 := { d := 18, rate := 24576, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-98304) }
private def b1_15 : Band1 := { d := 19, rate := 73728, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[1516690,1811602,2050340,2120557,1994167,1699255,0],[603867,421302,126390,0,70217,308955,603867]], rY := [[0,1591588,1886500,1956717,1928630,1689892,46811],[739620,561737,322999,0,365129,660041,954953]], pX := [[0],[1516690,1811602,2050340,2120557,1994167,1699255,0],[2120557,2415469,2654207,2724424,2598034,2415469,2120557,2415469,2654207,2724424,2598034,2303122,603867]], pY := [[0],[0,1591588,1886500,1956717,1928630,1689892,46811],[739620,2331208,2626120,2696337,2668250,2490367,2251629,2546541,2841453,2911670,2883583,2644845,1001764]], mX := 2120557, mY := 2251629 }
private def b1_16 : Band1 := { d := 21, rate := 49152, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-196608) }
private def b1_17 : Band1 := { d := 22, rate := 40960, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-163840), mY := 0 }
private def b1_18 : Band1 := { d := 23, rate := 90112, bX := (-12), bY := (-12), free := [22,45], frozen := [], rX := [[795794,1156242,1460516,1399661,1404343,1043895,0],[664722,416621,56173,60855,0,304274,664722]], rY := [[0,936228,1296676,1235821,1394980,1034532,46811],[767707,524288,163840,0,262144,622592,983040]], pX := [[0],[795794,1156242,1460516,1399661,1404343,1043895,0],[1460516,1820964,2125238,2064383,2069065,1820964,1460516,1820964,2125238,2064383,2069065,1708617,664722]], pY := [[0],[0,936228,1296676,1235821,1394980,1034532,46811],[767707,1703935,2064383,2003528,2162687,1919268,1558820,1919268,2279716,2218861,2378020,2017572,1029851]], mX := 1460516, mY := 1558820 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18]
private def menus1 : List (List (Nat × Nat)) := [[],[],[(0,0)],[(1,0)],[(2,0)],[],[(4,0)],[(1,1),(5,0)],[(0,1),(6,0)],[],[],[],[(9,0)],[(4,1),(10,0)],[],[(1,2),(5,1),(12,0)],[(13,0)],[],[(15,0)],[],[],[],[(18,0)],[],[(2,1)],[(9,1)],[(0,2),(6,1)],[],[],[],[],[(1,3),(5,2),(12,1)],[],[(13,1)],[(2,2),(4,2)],[],[],[(15,1)],[(0,3),(9,2)],[],[],[],[],[],[],[(18,1)],[],[],[(4,3)]]
private def domMs : List Nat := [7575371776,5369037824,35886270877184,35880901840384,35886270877184,16,35880901840384,54511862290688,54658428607232,268435456,274877906944,34359738368,35886270877184,54511862290688,70368744177664,54511862290688,35886270877184,8796093022208,35880901840384,140737488355328,32,16384,37049132949248,281474976710656,35886270877184,37066241514240,54658428607232,4,7575371776,8192,7575371776,54511862290688,8,37049132949248,54511862290688,64,7575371776,37049065840384,54511862290688,2,7575371776,4398046511104,7575371776,2199023255552,128,36352739512576,7575371776,1,35880901840384]
private def domL : List (List Nat) := [[16,17,18,23,24,25,30,31,32],[10,16,18,30,32],[9,10,11,15,16,18,19,21,22,26,27,29,30,32,33,37,39,45],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[9,10,11,15,16,18,19,21,22,26,27,29,30,32,33,37,39,45],[4],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[8,11,12,20,21,27,34,36,39,40,44,45],[8,9,11,12,15,19,20,21,27,29,33,34,36,37,39,40,44,45],[28],[38],[35],[9,10,11,15,16,18,19,21,22,26,27,29,30,32,33,37,39,45],[8,11,12,20,21,27,34,36,39,40,44,45],[46],[8,11,12,20,21,27,34,36,39,40,44,45],[9,10,11,15,16,18,19,21,22,26,27,29,30,32,33,37,39,45],[43],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[47],[5],[14],[8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,39,40,45],[48],[9,10,11,15,16,18,19,21,22,26,27,29,30,32,33,37,39,45],[8,9,11,12,15,19,21,27,29,33,34,36,37,39,40,45],[8,9,11,12,15,19,20,21,27,29,33,34,36,37,39,40,44,45],[2],[16,17,18,23,24,25,30,31,32],[13],[16,17,18,23,24,25,30,31,32],[8,11,12,20,21,27,34,36,39,40,44,45],[3],[8,9,10,11,12,15,19,21,22,26,27,29,33,36,37,39,40,45],[8,11,12,20,21,27,34,36,39,40,44,45],[6],[16,17,18,23,24,25,30,31,32],[8,9,10,11,12,15,19,21,22,27,29,33,36,37,39,40,45],[8,11,12,20,21,27,34,36,39,40,44,45],[1],[16,17,18,23,24,25,30,31,32],[42],[16,17,18,23,24,25,30,31,32],[41],[7],[8,12,21,27,36,40,45],[16,17,18,23,24,25,30,31,32],[0],[9,10,11,15,19,21,22,26,27,29,33,37,39,45]]
private def rows2 : List Int := [2080,2464,488,2270,1765,9680,1598,3813,3215,10000,2848,16744,1765,2640,11280,4311,1477,16952,1765,17160,15288,10640,2341,28944,1765,3494,3247,12560,2080,20488,2080,4322,8712,3205,3969,29232,2080,3488,3803,19656,2080,29520,2080,16328,17784,4069,2080,32400,1598]
private def cols2 : List Int := [0,0,0,0,0,0,0,0,3211,701,(-75),684,3156,0,0,739,(-1296),(-1688),(-1296),684,5169,4223,0,(-1688),(-2080),(-1688),(-28),4201,0,776,(-1296),(-1688),(-1296),721,5227,0,3305,776,0,759,3231,0,0,0,5367,4355,0,0,0]
private def b2_0 : BandAny := BandAny.b0 6 4 0 (-2) [5,11,17,23,29,35,41,47]
private def b2_1 : BandAny := BandAny.b0 10 8 (-2) 0 [9,19,29,39]
private def b2_2 : BandAny := BandAny.b0 11 20 0 0 [10,21,32,43]
private def b2_3 : BandAny := BandAny.b0 12 8 (-2) 0 [11,23,35,47]
private def b2_4 : BandAny := BandAny.b0 15 16 (-2) 2 [14,29,44]
private def b2_5 : BandAny := BandAny.b0 18 12 0 2 [17,35]
private def b2_6 : BandAny := BandAny.b0 20 16 0 0 [19,39]
private def b2_7 : BandAny := BandAny.b0 21 24 0 (-2) [20,41]
private def b2_8 : BandAny := BandAny.b0 22 20 2 0 [21,43]
private def b2_9 : BandAny := BandAny.b0 24 16 0 0 [23,47]
private def b2_10 : BandAny := BandAny.b1 2 2 (-62) (-70) [1,3,7,13,15,25,31,33,37,45] [47,23,35,41,11,17,19,29,39,27,43,21,5,9] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0
private def b2_11 : BandAny := BandAny.b1 3 4 (-34) (-26) [2,8,26,38] [47,23,35,41,11,17,44,29,20,32,5,14] [[1212,1190,1099,1121,1099,988,0],[209,188,140,118,70,48,0],[209,188,140,118,70,48,0],[236,188,140,118,70,48,0]] [[0,983,1005,989,1005,1011,22],[0,315,299,305,299,305,321],[0,315,228,305,299,305,321],[16,0,6,22,6,22,6]] [[0],[1212,1190,1099,1121,1099,988,0],[1421,1400,1378,1330,1309,1287,1239,1217,1169,1147,1099,988,0],[1630,1609,1588,1566,1518,1497,1475,1427,1405,1357,1335,1287,1265,1217,1195,1147,1099,988,0],[1866,1845,1824,1802,1754,1733,1711,1663,1641,1593,1571,1523,1501,1453,1431,1383,1335,1313,1265,1243,1195,1147,1099,988,0]] [[0],[0,983,1005,989,1005,1011,22],[0,983,1298,1320,1304,1320,1326,1310,1326,1310,1326,1332,343],[0,983,1298,1613,1635,1619,1635,1641,1625,1641,1625,1641,1647,1631,1647,1631,1647,1653,664],[16,999,1314,1629,1651,1635,1651,1657,1641,1657,1663,1657,1663,1647,1663,1669,1663,1669,1653,1669,1675,1669,1675,1659,670]] 1319 1647
private def b2_12 : BandAny := BandAny.b1 4 4 (-28) (-20) [3,7,15,31] [47,23,35,11,19,39,27,43] [[566,550,528,491,491,475,0],[112,96,2,58,37,21,0],[112,91,75,53,37,16,0],[42,58,74,53,37,16,0]] [[0,343,359,359,376,398,22],[24,104,0,168,248,328,344],[0,343,423,439,203,567,647],[0,80,160,176,224,304,384]] [[0],[566,550,528,491,491,475,0],[678,662,646,624,608,587,571,550,533,512,496,475,0],[790,774,758,737,721,699,683,662,646,625,608,587,571,550,533,512,496,475,0],[832,848,864,848,832,811,795,774,758,737,721,699,683,662,646,625,608,587,571,550,533,512,496,475,0]] [[0],[0,343,359,359,376,398,22],[24,367,447,463,511,591,671,687,703,704,726,742,366],[24,367,710,790,870,886,934,1014,1094,1110,1158,1238,1318,1334,1350,1351,1373,1389,1013],[24,367,710,790,870,950,1030,1046,1094,1174,1254,1270,1318,1398,1478,1494,1542,1622,1702,1718,1734,1735,1757,1773,1397]] 646 1254
private def b2_13 : BandAny := BandAny.b1 7 12 (-30) (-28) [6,13,34,48] [41,20,27] [[415,789,741,732,684,675,0],[93,84,458,410,401,9,0],[0,374,365,317,308,260,250],[799,790,722,732,684,675,0]] [[0,583,592,600,610,638,22],[0,706,1050,1430,1337,2297,2325],[0,8,18,46,54,63,72],[0,583,592,600,609,637,21]] [[0],[415,789,741,732,684,675,0],[508,882,873,1247,1199,1190,1142,1133,1085,1076,684,675,0],[508,882,1256,1247,1621,1612,1564,1555,1507,1498,1450,1441,1393,1384,1336,1326,935,925,250],[1307,1681,2055,2046,2420,2411,2402,2354,2345,2297,2288,2240,2231,2183,2174,2126,2116,2068,2059,2011,2001,1610,1600,925,250]] [[0],[0,583,592,600,610,638,22],[0,706,1289,1633,2013,2297,2880,2908,2917,2925,2935,2963,2347],[0,706,1289,1633,2013,2297,2880,2908,2917,2926,2954,2963,2971,2981,3009,3017,3026,3035,2419],[0,706,1289,1872,2216,2596,2880,3463,3491,3500,3509,3537,3546,3555,3564,3592,3601,3609,3618,3646,3654,3663,3672,3056,2440]] 2126 3564
private def b2_14 : BandAny := BandAny.b1 14 12 (-6) (-14) [13] [41,27] [[432,192,48,0,48,192,432]] [[2304,1680,1152,720,384,144,0]] [[0],[432,192,48,0,48,192,432]] [[0],[2304,1680,1152,720,384,144,0]] 0 (-48)
private def b2_15 : BandAny := BandAny.b2 9 12 (-4) (-4) 279 8 26 [35,17,44] [(8,176),(9,37),(11,55),(12,241),(15,32),(19,97),(20,35),(21,437),(27,137),(29,65),(33,129),(34,48),(36,221),(37,103),(39,120),(40,306),(44,0),(45,118)] [(8,144),(9,76),(11,23),(12,209),(15,0),(19,65),(20,4),(21,405),(27,106),(29,33),(33,98),(34,16),(36,190),(37,142),(39,88),(40,274),(44,39),(45,86)]
private def b2_16 : BandAny := BandAny.b2 16 16 (-6) (-6) 208 15 31 [47] [(8,1088),(11,512),(12,448),(20,192),(21,848),(27,128),(34,192),(36,272),(39,0),(40,272),(44,144),(45,80)] [(8,1088),(11,512),(12,448),(20,192),(21,848),(27,128),(34,192),(36,272),(39,0),(40,272),(44,144),(45,80)]
private def b2_17 : BandAny := BandAny.b2 17 32 0 0 1298 16 33 [] [(9,1062),(10,1190),(11,1079),(15,1024),(16,1115),(18,1115),(19,1079),(21,132),(22,1115),(26,1143),(27,154),(29,987),(30,1115),(32,1115),(33,1042),(37,987),(39,1004),(45,0)] [(8,304),(9,294),(10,230),(11,311),(12,359),(15,256),(19,311),(21,132),(22,155),(26,183),(27,154),(29,219),(33,274),(36,210),(37,219),(39,236),(40,284),(45,0)]
private def b2_18 : BandAny := BandAny.b2 19 36 0 0 1047 18 37 [] [(9,934),(10,1030),(11,951),(15,896),(19,951),(21,132),(22,955),(26,983),(27,154),(29,859),(33,914),(37,859),(39,876),(45,0)] [(8,277),(9,171),(10,75),(11,188),(12,332),(15,133),(19,188),(21,137),(22,0),(27,159),(29,96),(33,151),(36,183),(37,96),(39,113),(40,257),(45,5)]
private def b2_19 : BandAny := BandAny.b2 23 44 0 0 690 22 45 [] [(8,400),(9,678),(10,710),(11,695),(12,455),(15,640),(19,695),(21,132),(22,635),(26,663),(27,154),(29,603),(33,658),(36,306),(37,603),(39,620),(40,380),(45,0)] [(8,208),(12,263),(21,132),(27,154),(36,114),(40,188),(45,0)]
private def b2_20 : BandAny := BandAny.b3 5 8 0 (-4) 2506 4 24 34 [44,19,29,39,14,9] [(9,934),(10,1030),(11,951),(15,896),(16,891),(18,891),(19,951),(21,132),(22,955),(26,983),(27,154),(29,859),(30,891),(32,891),(33,914),(37,859),(39,876),(45,0)] [(9,934),(10,1030),(11,951),(15,896),(16,891),(18,891),(19,951),(21,132),(22,955),(26,983),(27,154),(29,859),(30,891),(32,891),(33,914),(37,859),(39,876),(45,0)] [(8,566),(11,0),(12,566),(20,585),(21,636),(27,585),(34,585),(36,586),(39,40),(40,606),(44,557),(45,525)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),1964,1885,1981,(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),1830,1926,1921,1842,1921,1981,1902,(-1),(-1),(-1)],[(-1),(-1),1066,1889,1985,1906,1847,1917,2013,1934,1105,(-1),(-1)],[(-1),1028,1851,1846,1889,1921,1906,1921,1944,1874,1934,1105,(-1)],[(-1),1087,1755,1787,1793,1889,1938,1906,1827,1842,1865,1137,(-1)],[(-1),991,1814,1846,1750,1846,1869,1874,1767,1874,1897,1068,(-1)],[(-1),(-1),991,1814,1008,1831,1782,1842,1013,1859,1030,(-1),(-1)],[(-1),(-1),(-1),1718,1750,1735,1767,1773,1767,1790,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),859,891,1735,891,914,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),859,(-1),876,(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def b2_21 : BandAny := BandAny.b3 8 8 (-6) (-4) 3157 7 15 31 [47,23,39] [(8,521),(11,0),(12,352),(20,352),(21,595),(27,296),(34,260),(36,501),(39,0),(40,352),(44,501),(45,377)] [(8,238),(11,0),(12,708),(20,1207),(21,1006),(27,1100),(34,1187),(36,1034),(39,512),(40,884),(44,1356),(45,1256)] [(8,521),(11,0),(12,992),(20,1459),(21,995),(27,1352),(34,1439),(36,1285),(39,480),(40,1136),(44,1608),(45,1508)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),521,1229,(-1),(-1),708,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),1728,(-1),(-1),1207,1559,(-1)],[(-1),1527,(-1),(-1),1006,1358,(-1),1621,(-1),(-1),1100,1452,(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),1802,1708,(-1),(-1),1187,1539,1503],[(-1),(-1),1555,(-1),(-1),1034,1695,(-1),512,884,1236,(-1),1539],[(-1),(-1),(-1),1877,1777,(-1),1782,1708,1608,(-1),1207,1559,1483],[(-1),1629,(-1),(-1),1107,1479,(-1),1601,1708,1608,1100,1452,(-1)],[(-1),(-1),1951,1851,(-1),(-1),(-1),1688,1652,1552,1187,1539,(-1)],[(-1),(-1),(-1),(-1),(-1),1034,1386,(-1),1688,1564,(-1),(-1),(-1)],[(-1),(-1),(-1),1857,1757,(-1),1356,1708,1608,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),1757,(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def b2_22 : BandAny := BandAny.b3 13 24 0 0 1468 12 25 38 [] [(9,934),(10,1030),(11,951),(15,896),(16,891),(18,891),(19,951),(21,132),(22,955),(26,983),(27,154),(29,859),(30,891),(32,891),(33,914),(37,859),(39,876),(45,0)] [(8,272),(9,165),(11,183),(12,327),(15,128),(19,183),(21,132),(27,153),(29,91),(33,145),(34,0),(36,177),(37,91),(39,108),(40,252),(45,0)] [(8,287),(11,0),(12,320),(20,242),(21,265),(27,296),(34,255),(36,332),(39,65),(40,385),(44,185),(45,245)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),1206,1302,1223,1117,1261,1357,1278,(-1),(-1),(-1)],[(-1),(-1),1168,1163,1158,1163,1223,1218,1213,1218,1278,(-1),(-1)],[(-1),404,1227,1162,1083,1138,1282,1148,1087,1183,1310,481,(-1)],[(-1),1028,1131,1163,1121,1163,1186,1218,1175,1218,1241,1104,(-1)],[(-1),1087,987,1131,1207,1148,1042,1186,1282,1203,1097,1136,(-1)],[(-1),991,1073,1068,1023,1068,1148,1143,1044,1143,1203,1067,154],[(-1),309,1132,1046,1008,1063,1207,1074,1012,1091,1235,914,(-1)],[(-1),(-1),1036,1068,982,1068,1111,1143,999,1143,1166,(-1),(-1)],[(-1),(-1),(-1),1036,859,1053,967,1111,914,1128,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),177,859,(-1),876,252,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def bands2 : List BandAny := [b2_0,b2_1,b2_2,b2_3,b2_4,b2_5,b2_6,b2_7,b2_8,b2_9,b2_10,b2_11,b2_12,b2_13,b2_14,b2_15,b2_16,b2_17,b2_18,b2_19,b2_20,b2_21,b2_22]
private def menus2 : List (List Nat) := [[],[10],[11],[10,12],[20],[],[13],[10,12,21],[11,15],[],[],[],[22],[10,13,14],[],[10,12,16,21],[17],[],[18],[],[],[],[19],[],[20],[10,22],[11,15],[],[],[],[],[10,12,16,21],[],[10,17],[13,20],[],[],[10,18],[11,22],[],[],[],[],[],[],[10,19],[],[],[13]]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 4096 245773 rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - 4096 * (4 * (57192 + 1)) ≤ 245773)) = true := by rfl
private theorem ok_dm : checkDomMasks domL domMs = true := by rfl
private theorem ok_domL : domL.length = 49 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s2 : checkS2 pins 2 rows2 cols2 domL bands2 menus2 = true := by rfl
private theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < 2 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2
    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb
end C_46_38_eq10

namespace C_46_38_ne10
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(5,4),(10,38),(11,35),(14,46),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(32,3),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,268435456,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rows1 : List Int := [12923586,13710018,(-2558163),13729228,10885191,19824640,(-2458729),(-1307330),1557046,15454633,5832704,34291712,10978975,13836571,23101440,(-23856798),9653567,34717696,10603839,35143680,31309824,21790720,12464835,59277312,10885191,15973270,(-14740514),25722880,12923586,41959424,12923586,(-3081321),17842176,15194749,(-1627099),59867136,12923586,15854629,(-14933732),40255488,12923586,60456960,12923586,33439744,36421632,16550665,12923586,66355200,1]
private def cols1 : List Int := [0,0,0,0,0,0,0,0,(-2209580),(-7376190),(-8757530),(-7336642),(-2220879),0,0,(-7285795),(-11317954),(-12120770),(-11317954),(-7297095),1953086,(-307341),(-8745101),(-12120770),(-12923586),(-12120770),(-8664876),(-96044),1745178,(-7236078),(-11317954),(-12120770),(-11317954),(-7247378),2002803,0,(-2043480),(-7196531),0,(-7156983),(-2054780),0,0,0,2111276,0,0,0,0]
private def b1_0 : Band1 := { d := 3, rate := 8192, bX := (-34), bY := (-26), free := [2,8,26,38], frozen := [47,23,35,41,11,17,44,29,20,32,5,14], rX := [[0,14676109,14557466,14598144,14549557,14409445,12554099],[0,14676109,14394756,14578935,14337130,14481761,14433174],[0,14676109,14394756,14578935,14246735,14481761,14433174],[404515,355928,0,258754,92654,161580,112993]], rY := [[211297,2013537,1980769,1948001,1980769,1933312,0],[27118,230506,39547,230506,0,230506,197738],[27118,230506,39548,230506,0,230506,197738],[484740,451972,323160,451972,0,451972,353668]], pX := [[0],[0,14676109,14557466,14598144,14549557,14409445,12554099],[0,14676109,29352218,29233575,29274253,29225666,29177079,29128492,29079905,29031318,28982731,28842619,26987273],[0,14676109,29352218,44028327,43909684,43950362,43901775,43853188,43804601,43756014,43707427,43658840,43610253,43561666,43513079,43464492,43415905,43275793,41420447],[404515,15080624,29756733,44432842,44384255,44354877,44306290,44257703,44209116,44160529,44111942,44063355,44014768,43966181,43917594,43869007,43820420,43771833,43723246,43674659,43626072,43577485,43528898,43388786,41533440]], pY := [[0],[211297,2013537,1980769,1948001,1980769,1933312,0],[238415,2040655,2244043,2211275,2244043,2211275,2244043,2211275,2178507,2211275,2178507,2131050,197738],[265533,2067773,2271161,2474549,2441781,2474549,2441781,2474549,2441781,2474549,2441781,2474549,2441781,2409013,2441781,2409013,2376245,2328788,395476],[750273,2552513,2755901,2959289,2926521,2959289,2926521,2959289,2926521,2959289,2926521,2959289,2926521,2893753,2926521,2893753,2926521,2893753,2860985,2893753,2860985,2828217,2780760,2682456,749144]], mX := 43787652, mY := 2893753 }
private def b1_1 : Band1 := { d := 4, rate := 8192, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[12429,811290,799991,670049,750274,631631,0],[0,18322397,18314487,18303188,18270420,18259121,18251211],[0,42339646,43138507,43008565,43094440,42695574,43075231],[474571,0,537847,407905,493780,461012,474571]], rY := [[211297,702817,781912,574005,742365,714116,0],[298302,361578,344629,538977,0,766093,845189],[807901,1161569,1640660,1703936,0,1881335,2045175],[898296,885866,1731055,1794331,0,1971730,2135570]], pX := [[0],[12429,811290,799991,670049,750274,631631,0],[12429,18334826,19133687,19125777,19114478,19103179,19070411,19062501,19051202,19009395,19001485,18882842,18251211],[12429,42352075,60674472,61473333,62272194,62264284,62252985,62241686,62208918,62201008,62189709,62178410,62145642,62137732,62126433,62084626,62076716,61958073,61326442],[487000,42826646,61149043,61947904,62746765,62738855,62810041,62802131,62790832,62779533,62746765,62738855,62727556,62716257,62683489,62675579,62664280,62652981,62620213,62612303,62601004,62559197,62551287,62432644,61801013]], pY := [[0],[211297,702817,781912,574005,742365,714116,0],[509599,1001119,1080214,1143490,1241794,1320889,1468910,1548006,1627101,1508458,1587554,1559305,845189],[1317500,1809020,2162688,2641779,2720874,2784150,2882454,3046294,3125389,3188666,3286969,3366064,3514085,3593181,3672276,3553633,3632729,3604480,2890364],[2215796,2707316,3060984,3540075,3893743,4372834,4451929,4515205,4613509,4777349,4856444,4919721,5018024,5181864,5260959,5324236,5422539,5501634,5649655,5728751,5807846,5689203,5768299,5740050,5025934]], mX := 62683489, mY := 4886953 }
private def b1_2 : Band1 := { d := 5, rate := 16384, bX := (-26), bY := (-22), free := [4,9,24,34], frozen := [44,19,29,39,14], rX := [[837279,1794331,1769472,1744614,1719755,1614672,0],[24858,24858,0,957051,474571,907334,802251],[837278,1794330,1769472,1744613,1719755,1614671,0],[0,18636518,18674935,18674935,18674935,18650077,18625218]], rY := [[211298,1685858,1659869,1648570,1620322,1605632,0],[2065514,1999978,1784161,1519757,0,438413,123162],[211297,1685857,1659869,1648569,1620321,1605632,0],[1285861,1134450,1205636,1177388,0,1134450,1123151]], pX := [[0],[837279,1794331,1769472,1744614,1719755,1614672,0],[862137,1819189,1819189,1794331,2751382,2726523,2701665,2676806,2651948,2627089,2522006,2416923,802251],[1699415,2656467,3613519,3613519,3588661,4545712,4520854,4495995,4471137,4446278,4421420,4396561,4371703,4346844,4241761,4136678,4031594,2416923,802251],[1699415,20335933,21292985,22250037,22288454,22288454,23182230,23220647,23220647,23220647,23195789,23170931,23146072,23121214,23096355,23071497,23046638,23021780,22996921,22972062,22866979,22761896,22656812,21042141,19427469]], pY := [[0],[211298,1685858,1659869,1648570,1620322,1605632,0],[2276812,3751372,3725383,3714084,3685836,3671146,3605610,3389793,3125389,2058735,2044045,1728794,123162],[2488109,3962669,5437229,5411241,5399941,5373953,5362653,5334405,5319716,5291468,5276778,5211242,4995425,4731021,3664367,3649677,3334426,1728794,123162],[3773970,5248530,6723090,6697102,6685802,6659814,6648514,6620266,6605577,6577329,6562639,6497104,6485804,6457556,6442867,6414619,6399929,6334393,6118576,5854172,4787518,4772828,4457577,2851945,1246313]], mX := 23121214, mY := 6497104 }
private def b1_3 : Band1 := { d := 6, rate := 8192, bX := 0, bY := (-2), free := [], frozen := [47,23,35,41,11,17,29,5], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-32768) }
private def b1_4 : Band1 := { d := 7, rate := 24576, bX := (-30), bY := (-28), free := [6,13,34,48], frozen := [41,20,27], rX := [[0,16103212,16004908,15973270,15955191,15923553,14800402],[769483,737845,1441792,1410154,1392075,571745,0],[0,703947,672309,640671,622592,524288,492650],[0,13644482,13546178,13514540,13496461,13464823,12341672]], rY := [[211297,1194337,1186428,1076824,1146880,1205636,0],[0,1615801,2598841,3415782,2477939,4390912,4460968],[106213,7909,0,58756,27118,19209,11299],[211297,1194337,1186428,1076824,1146880,1205636,0]], pX := [[0],[0,16103212,16004908,15973270,15955191,15923553,14800402],[769483,16872695,16841057,17545004,17513366,17495287,17396983,17365345,17347266,17315628,16495298,15923553,14800402],[769483,16872695,17576642,17545004,18248951,18217313,18199234,18167596,18135958,18117879,18019575,17987937,17969858,17938220,17839916,17808278,16987948,16416203,15293052],[769483,16872695,30517177,31221124,31189486,31893433,31861795,31843716,31812078,31780440,31762361,31664057,31632419,31614340,31582702,31484398,31466319,31434681,31403043,31304739,31273101,30452771,29881026,28757875,27634724]], pY := [[0],[211297,1194337,1186428,1076824,1146880,1205636,0],[211297,1827098,2810138,3793178,4610119,4602210,5585249,5655305,5647396,5537792,5607848,5666604,4460968],[317510,1933311,2916351,3899391,4716332,4708423,5691462,5761518,5753609,5655305,5714061,5772817,5674514,5666605,5725360,5693722,5685813,5677903,4472267],[528807,2144608,3127648,4110688,5093728,5910669,5902760,6885799,6955855,6947946,6940037,6908398,6967154,6959245,6860942,6919697,6978453,6880150,6872241,6930996,6899358,6891449,6883539,5677903,4472267]], mX := 31484398, mY := 6860942 }
private def b1_5 : Band1 := { d := 8, rate := 16384, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[37287,102823,19208,97174,31638,0,31638],[0,11299,71185,5649,65536,0,65536],[65536,102824,71186,5650,65536,0,65536]], rY := [[786432,589824,393216,327680,131072,196608,0],[589824,524288,458752,262144,65536,0,65536],[589824,524288,458752,262144,65536,0,65536]], pX := [[0],[37287,102823,19208,97174,31638,0,31638],[37287,102823,114122,174008,108473,168359,102823,168359,102823,162710,97174,65536,97174],[102823,168359,205647,239544,276832,245194,271183,239545,271183,239545,265534,233896,168360,233895,168360,228246,162710,131072,162710]], pY := [[0],[786432,589824,393216,327680,131072,196608,0],[1376256,1310720,1245184,1048576,851968,786432,851968,655360,458752,393216,196608,262144,65536],[1966080,1900544,1835008,1769472,1703936,1507328,1441792,1376256,1310720,1114112,917504,851968,917504,720896,524288,458752,262144,327680,131072]], mX := 168360, mY := 851968 }
private def b1_6 : Band1 := { d := 9, rate := 24576, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[393216,98304,0,20338,28248,126552,146891],[0,16395864,16297560,16317899,16416203,16424113,16444451]], rY := [[491520,196608,98304,0,98304,207907,109603],[491520,196608,98304,0,98304,207907,109603]], pX := [[0],[393216,98304,0,20338,28248,126552,146891],[393216,16789080,16690776,16711115,16809419,16817329,16837667,16542755,16444451,16542755,16563094,16571004,16591342]], pY := [[0],[491520,196608,98304,0,98304,207907,109603],[983040,688128,589824,491520,589824,699427,601123,306211,207907,306211,415814,317510,219206]], mX := 16444451, mY := 207907 }
private def b1_7 : Band1 := { d := 10, rate := 16384, bX := (-10), bY := 0, free := [9], frozen := [19,29,39], rX := [[1638400,1048576,589824,262144,65536,0,65536]], rY := [[0,65536,262144,589824,1048576,1638400,2359296]], pX := [[0],[1638400,1048576,589824,262144,65536,0,65536]], pY := [[0],[0,65536,262144,589824,1048576,1638400,2359296]], mX := 0, mY := 0 }
private def b1_8 : Band1 := { d := 12, rate := 16384, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-65536), mY := 0 }
private def b1_9 : Band1 := { d := 13, rate := 49152, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[1741224,1794331,1597723,1650830,1597723,1614672,0],[0,292652,96044,149151,96044,126552,0],[0,31487788,31651628,31525076,31555584,31502477,31555584]], rY := [[211297,1685857,1566084,1554785,1526536,1683597,0],[257625,230506,39548,99434,0,241806,46327],[224856,196608,0,65536,11299,207907,144631]], pX := [[0],[1741224,1794331,1597723,1650830,1597723,1614672,0],[1741224,2033876,2086983,1890375,1943482,1890375,1920883,1794331,1777382,1724275,1741224,1614672,0],[1741224,33229012,33521664,33685504,33738611,33612059,33642567,33589460,33642567,33445959,33499066,33445959,33476467,33349915,33332966,33279859,33296808,33170256,31555584]], pY := [[0],[211297,1685857,1566084,1554785,1526536,1683597,0],[468922,1943482,1916363,1812410,1785291,1941222,1927663,1807890,1796591,1768342,1925403,1729924,46327],[693778,2168338,2141219,2112971,2010147,2166078,2152519,2124271,2060994,1993199,2150259,2135570,2072294,2004498,1976249,2133310,2070034,1874555,190958]], mX := 33445959, mY := 1993199 }
private def b1_10 : Band1 := { d := 14, rate := 24576, bX := (-6), bY := (-14), free := [13], frozen := [41,27], rX := [[884736,393216,98304,0,98304,393216,884736]], rY := [[4718592,3440640,2359296,1474560,786432,294912,0]], pX := [[0],[884736,393216,98304,0,98304,393216,884736]], pY := [[0],[4718592,3440640,2359296,1474560,786432,294912,0]], mX := 0, mY := (-98304) }
private def b1_11 : Band1 := { d := 15, rate := 32768, bX := (-2), bY := 2, free := [], frozen := [44,29,14], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-131072), mY := (-131072) }
private def b1_12 : Band1 := { d := 16, rate := 32768, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[1179648,524288,131072,0,131072,0,131072],[0,22128004,21734788,21603716,21734788,21603716,21734788]], rY := [[1179648,524288,131072,0,131072,340109,209037],[1310720,655360,262144,131072,0,105083,340109]], pX := [[0],[1179648,524288,131072,0,131072,0,131072],[1179648,23307652,22914436,22783364,22914436,22783364,22914436,22259076,21865860,21734788,21865860,21734788,21865860]], pY := [[0],[1179648,524288,131072,0,131072,340109,209037],[2490368,1835008,1441792,1310720,1441792,1650829,1519757,864397,471181,340109,471181,680218,549146]], mX := 21734788, mY := 340109 }
private def b1_13 : Band1 := { d := 17, rate := 65536, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[2098282,2122011,2254212,2386414,2204496,1942352,0],[288132,444062,181918,0,132202,264403,288132]], rY := [[211297,2013537,2236133,2290370,2196586,2024836,0],[595474,510729,338979,0,299432,522028,384177]], pX := [[0],[2098282,2122011,2254212,2386414,2204496,1942352,0],[2386414,2542344,2566073,2698274,2830476,2648558,2386414,2518616,2650817,2674546,2492628,2230484,288132]], pY := [[0],[211297,2013537,2236133,2290370,2196586,2024836,0],[806771,2609011,2831607,2885844,2801099,2707315,2535565,2758161,2812398,2718614,2580763,2409013,384177]], mX := 2386414, mY := 2535565 }
private def b1_14 : Band1 := { d := 18, rate := 24576, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-98304) }
private def b1_15 : Band1 := { d := 19, rate := 73728, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[1819189,1794331,1959300,2025966,1909583,1614671,0],[206777,411295,116383,0,66666,231635,206777]], rY := [[211297,1685857,1941221,1929922,1901674,1697156,0],[538977,244065,39547,11299,0,255364,550276]], pX := [[0],[1819189,1794331,1959300,2025966,1909583,1614671,0],[2025966,2230484,2205626,2370595,2437261,2320878,2025966,2190935,2257601,2232743,2116360,1821448,206777]], pY := [[0],[211297,1685857,1941221,1929922,1901674,1697156,0],[750274,2224834,2480198,2468899,2440651,2236133,1941221,2236133,2491497,2480198,2451950,2247432,550276]], mX := 2025966, mY := 1941221 }
private def b1_16 : Band1 := { d := 21, rate := 49152, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-196608) }
private def b1_17 : Band1 := { d := 22, rate := 40960, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-163840), mY := 0 }
private def b1_18 : Band1 := { d := 23, rate := 90112, bX := (-12), bY := (-12), free := [22,45], frozen := [], rX := [[778522,1138970,1480209,1344617,1359307,998859,0],[701687,481350,120902,135592,0,341239,701687]], rY := [[211297,1030497,1390945,1248573,1351397,1041796,0],[873437,512989,203388,0,163840,524288,662140]], pX := [[0],[778522,1138970,1480209,1344617,1359307,998859,0],[1480209,1840657,2181896,2046304,2060994,1840657,1480209,1840657,2181896,2046304,2060994,1700546,701687]], pY := [[0],[211297,1030497,1390945,1248573,1351397,1041796,0],[1084734,1903934,2264382,2122010,2224834,1915233,1554785,1915233,2053085,1910713,2013537,1703936,662140]], mX := 1480209, mY := 1554785 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18]
private def menus1 : List (List (Nat × Nat)) := [[],[],[(0,0)],[(1,0)],[(2,0)],[],[(4,0)],[(1,1),(5,0)],[(0,1),(6,0)],[(2,1),(7,0)],[],[],[(9,0)],[(4,1),(10,0)],[],[(1,2),(5,1),(12,0)],[(13,0)],[],[(15,0)],[],[],[],[(18,0)],[],[(2,2)],[(9,1)],[(0,2),(6,1)],[],[],[],[],[(1,3),(5,2),(12,1)],[],[(13,1)],[(2,3),(4,2)],[],[],[(15,1)],[(0,3),(9,2)],[],[],[],[],[],[],[(18,1)],[],[],[(4,3)]]
private def domMs : List Nat := [7575371776,5369036800,35885734004224,35880901840384,35880901840384,16,35880901840384,54512130726144,37066510998272,54511728072960,274877906944,34359738368,35886270877184,54443411249152,70368744177664,54512130726144,35885196807680,8796093022208,35880901840384,140737488355328,32,16384,35880901840384,281474976710656,35880901840384,37039934839552,37066510998272,4,7575371776,8192,7575371776,54512130726144,8,35880834731520,54512130726144,64,7575371776,37048927427328,54512130726144,2,7575371776,4398046511104,7575371776,2199023255552,128,36370187817216,7575371776,1,35880901840384]
private def domL : List (List Nat) := [[16,17,18,23,24,25,30,31,32],[16,18,30,32],[9,10,15,16,18,19,21,22,26,27,30,32,33,37,39,45],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[4],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[8,11,12,20,21,27,28,34,36,39,40,44,45],[8,9,11,12,15,19,20,21,27,28,29,33,34,36,37,39,40,45],[8,11,12,20,21,34,36,39,40,44,45],[38],[35],[9,10,11,15,16,18,19,21,22,26,27,29,30,32,33,37,39,45],[11,12,20,21,27,28,34,39,40,44,45],[46],[8,11,12,20,21,27,28,34,36,39,40,44,45],[9,10,11,15,19,21,22,26,27,29,32,33,37,39,45],[43],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[47],[5],[14],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[48],[9,10,11,15,19,21,22,26,27,29,33,37,39,45],[8,9,11,12,15,19,21,27,36,37,39,40,45],[8,9,11,12,15,19,20,21,27,28,29,33,34,36,37,39,40,45],[2],[16,17,18,23,24,25,30,31,32],[13],[16,17,18,23,24,25,30,31,32],[8,11,12,20,21,27,28,34,36,39,40,44,45],[3],[9,10,11,15,19,21,22,27,29,33,37,39,45],[8,11,12,20,21,27,28,34,36,39,40,44,45],[6],[16,17,18,23,24,25,30,31,32],[8,9,11,12,15,19,21,29,33,36,37,39,40,45],[8,11,12,20,21,27,28,34,36,39,40,44,45],[1],[16,17,18,23,24,25,30,31,32],[42],[16,17,18,23,24,25,30,31,32],[41],[7],[8,12,21,27,28,34,36,40,45],[16,17,18,23,24,25,30,31,32],[0],[9,10,11,15,19,21,22,26,27,29,33,37,39,45]]
private def rows2 : List Int := [3118,3310,2408,3279,2618,4840,2954,4029,3846,3698,1424,8372,3004,3443,5640,4316,2860,8476,3004,8580,7644,5320,3292,14472,2618,3869,3830,6280,3118,10244,3118,4231,4356,3725,3870,14616,3118,3869,3966,9828,3118,14760,3118,8164,8892,4145,3118,16200,2957]
private def cols2 : List Int := [0,0,0,0,0,0,0,0,(-473),(-1711),(-2093),(-1705),(-465),0,0,(-1709),(-2726),(-2922),(-2726),(-1701),503,0,(-2086),(-2922),(-3118),(-2922),(-2066),10,489,(-1707),(-2726),(-2922),(-2726),(-1699),535,0,(-419),(-1703),0,(-1697),(-461),0,0,0,542,56,0,0,0]
private def b2_0 : BandAny := BandAny.b0 6 2 0 (-2) [5,11,17,23,29,35,41,47]
private def b2_1 : BandAny := BandAny.b0 11 10 0 0 [10,21,32,43]
private def b2_2 : BandAny := BandAny.b0 12 4 (-2) 0 [11,23,35,47]
private def b2_3 : BandAny := BandAny.b0 15 8 (-2) 2 [14,29,44]
private def b2_4 : BandAny := BandAny.b0 18 6 0 2 [17,35]
private def b2_5 : BandAny := BandAny.b0 20 8 0 0 [19,39]
private def b2_6 : BandAny := BandAny.b0 21 12 0 (-2) [20,41]
private def b2_7 : BandAny := BandAny.b0 22 10 2 0 [21,43]
private def b2_8 : BandAny := BandAny.b0 24 8 0 0 [23,47]
private def b2_9 : BandAny := BandAny.b1 2 1 (-70) (-70) [1,3,7,9,13,15,25,31,33,37,45] [47,23,35,41,11,17,19,29,39,27,43,21,5] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] [[0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] 0 0
private def b2_10 : BandAny := BandAny.b1 3 2 (-34) (-26) [2,8,26,38] [47,23,35,41,11,17,44,29,20,32,5,14] [[546,530,482,498,482,431,0],[96,80,64,48,32,16,0],[96,80,64,48,32,16,0],[96,80,64,48,32,16,0]] [[10,476,484,452,484,456,0],[0,8,0,0,0,0,8],[16,24,0,16,16,16,24],[8,8,0,8,0,8,8]] [[0],[546,530,482,498,482,431,0],[642,626,610,594,578,562,546,530,514,498,482,431,0],[738,722,706,690,674,658,642,626,610,594,578,562,546,530,514,498,482,431,0],[834,818,802,786,770,754,738,722,706,690,674,658,642,626,610,594,578,562,546,530,514,498,482,431,0]] [[0],[10,476,484,452,484,456,0],[10,476,484,492,484,492,484,484,492,484,492,464,8],[26,492,500,508,516,508,516,508,508,516,508,516,508,508,516,508,516,488,32],[34,500,508,516,524,524,524,524,516,524,524,524,524,516,524,524,524,524,516,524,524,524,524,496,40]] 570 516
private def b2_11 : BandAny := BandAny.b1 4 2 (-28) (-20) [3,7,15,31] [47,23,35,11,19,39,27,43] [[203,209,215,204,213,200,0],[6,12,4,10,2,8,0],[29,35,40,0,38,30,36],[0,40,48,40,46,38,44]] [[10,156,164,158,166,148,0],[0,8,16,40,80,88,96],[0,24,64,72,0,104,144],[0,24,64,72,80,104,144]] [[0],[203,209,215,204,213,200,0],[209,215,221,227,219,225,217,223,215,221,213,200,0],[238,244,250,256,262,267,260,265,258,263,256,261,253,259,251,257,249,236,36],[238,278,286,292,298,304,310,315,308,313,306,311,304,309,302,307,300,305,297,303,295,301,293,280,80]] [[0],[10,156,164,158,166,148,0],[10,156,164,172,196,236,244,252,260,254,262,244,96],[10,156,180,220,228,236,260,300,308,316,340,380,388,396,404,398,406,388,240],[10,156,180,220,244,284,292,300,324,364,372,380,404,444,452,460,484,524,532,540,548,542,550,532,384]] 302 372
private def b2_12 : BandAny := BandAny.b1 5 4 (-26) (-22) [4,9,24,34] [44,19,29,39,14] [[188,450,407,432,405,415,0],[17,43,0,261,95,244,228],[451,450,407,432,405,415,0],[0,144,160,160,144,143,127]] [[10,396,370,386,364,376,0],[478,462,454,359,0,120,80],[10,396,370,386,364,376,0],[79,0,69,53,37,43,49]] [[0],[188,450,407,432,405,415,0],[205,467,493,450,711,668,694,678,676,660,659,643,228],[656,918,944,943,1162,1161,1145,1144,1128,1126,1110,1109,1093,1091,1075,1074,1058,643,228],[656,918,1062,1088,1162,1306,1322,1322,1321,1305,1304,1288,1287,1271,1269,1253,1252,1236,1234,1218,1217,1201,1185,770,355]] [[0],[10,396,370,386,364,376,0],[488,874,858,864,848,854,838,830,735,484,496,456,80],[498,884,1270,1254,1260,1244,1250,1234,1240,1224,1230,1214,1206,1111,860,872,832,456,80],[577,963,1349,1333,1339,1323,1329,1313,1319,1303,1309,1293,1299,1283,1289,1273,1279,1263,1255,1160,915,921,881,505,129]] 1271 1293
private def b2_13 : BandAny := BandAny.b1 7 6 (-30) (-28) [6,13,34,48] [41,20,27] [[94,329,300,313,298,296,0],[26,11,246,231,214,2,0],[0,235,220,205,203,188,187],[209,329,300,313,298,296,0]] [[10,276,273,267,267,268,0],[0,266,544,713,625,1105,1105],[296,290,287,280,0,281,279],[6,272,270,263,264,264,0]] [[0],[94,329,300,313,298,296,0],[120,355,340,575,560,559,544,542,527,510,298,296,0],[120,355,590,575,810,795,794,779,777,762,747,746,731,729,714,697,485,483,187],[329,564,799,919,1019,1139,1124,1123,1108,1107,1092,1090,1075,1073,1059,1044,1042,1027,1025,1010,993,781,779,483,187]] [[0],[10,276,273,267,267,268,0],[10,276,554,820,989,1115,1381,1381,1378,1372,1373,1373,1105],[306,572,850,1116,1285,1411,1677,1677,1674,1668,1669,1669,1663,1660,1657,1654,1654,1652,1384],[312,578,856,1122,1388,1557,1683,1949,1949,1947,1944,1941,1941,1939,1933,1933,1933,1927,1924,1922,1918,1918,1916,1652,1384]] 1044 1933
private def b2_14 : BandAny := BandAny.b1 10 4 (-10) 0 [9] [19,29,39] [[400,256,144,64,16,0,16]] [[0,16,64,144,256,400,576]] [[0],[400,256,144,64,16,0,16]] [[0],[0,16,64,144,256,400,576]] 0 0
private def b2_15 : BandAny := BandAny.b1 14 6 (-6) (-14) [13] [41,27] [[216,96,24,0,24,96,216]] [[1152,840,576,360,192,72,0]] [[0],[216,96,24,0,24,96,216]] [[0],[1152,840,576,360,192,72,0]] 0 (-24)
private def b2_16 : BandAny := BandAny.b2 9 6 (-4) (-4) 163 8 26 [35,17,44] [(8,92),(9,6),(11,0),(12,92),(15,12),(19,12),(20,20),(21,103),(27,85),(28,74),(29,42),(33,42),(34,19),(36,102),(37,62),(39,56),(40,152),(45,95)] [(8,92),(9,22),(11,0),(12,92),(15,12),(19,12),(20,20),(21,103),(27,85),(28,74),(29,42),(33,42),(34,19),(36,101),(37,77),(39,56),(40,152),(45,95)]
private def b2_17 : BandAny := BandAny.b2 16 8 (-6) (-6) 116 15 31 [47] [(8,544),(11,256),(12,224),(20,96),(21,436),(27,64),(28,340),(34,96),(36,148),(39,0),(40,148),(44,84),(45,52)] [(8,544),(11,256),(12,224),(20,96),(21,435),(27,64),(28,339),(34,96),(36,147),(39,0),(40,147),(44,83),(45,51)]
private def b2_18 : BandAny := BandAny.b2 17 16 0 0 544 16 33 [] [(9,472),(10,530),(11,466),(15,469),(19,461),(21,56),(22,522),(26,502),(27,46),(29,467),(32,514),(33,459),(37,463),(39,457),(45,0)] [(9,87),(10,49),(11,81),(15,85),(19,77),(21,56),(22,42),(27,46),(29,83),(33,75),(37,78),(39,72),(45,0)]
private def b2_19 : BandAny := BandAny.b2 19 18 0 0 416 18 37 [] [(9,408),(10,450),(11,402),(15,405),(19,397),(21,56),(22,442),(26,422),(27,46),(29,403),(33,395),(37,399),(39,393),(45,0)] [(8,93),(9,23),(11,17),(12,85),(15,21),(19,13),(21,56),(29,19),(33,11),(36,38),(37,14),(39,8),(40,80),(45,0)]
private def b2_20 : BandAny := BandAny.b2 23 22 0 0 252 22 45 [] [(9,280),(10,290),(11,274),(15,278),(19,270),(21,57),(22,282),(26,263),(27,47),(29,276),(33,267),(37,271),(39,265),(45,0)] [(8,73),(12,64),(21,67),(27,58),(28,46),(34,0),(36,18),(40,60),(45,11)]
private def b2_21 : BandAny := BandAny.b3 8 4 (-6) (-4) 1724 7 15 31 [47,23,39] [(8,296),(11,4),(12,208),(20,208),(21,317),(27,211),(28,320),(34,178),(36,246),(39,0),(40,208),(44,254),(45,231)] [(8,195),(11,0),(12,427),(20,701),(21,469),(27,687),(28,617),(34,671),(36,543),(39,251),(40,505),(44,759),(45,688)] [(8,276),(11,0),(12,507),(20,779),(21,514),(27,733),(28,696),(34,749),(36,619),(39,249),(40,581),(44,837),(45,767)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),296,723,(-1),(-1),431,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),997,(-1),(-1),705,909,(-1)],[(-1),765,(-1),(-1),473,744,(-1),983,(-1),(-1),691,895,(-1)],[(-1),913,(-1),(-1),621,825,1018,967,(-1),(-1),675,879,912],[(-1),(-1),839,(-1),(-1),547,1021,(-1),255,509,713,(-1),879],[934,(-1),(-1),1055,984,(-1),1007,967,896,(-1),701,909,882],[(-1),860,(-1),(-1),568,822,991,933,967,932,687,895,(-1)],[(-1),863,1076,1005,617,825,(-1),917,970,918,671,879,(-1)],[(-1),(-1),1079,1008,(-1),543,751,(-1),937,902,(-1),(-1),(-1)],[(-1),(-1),(-1),1005,934,(-1),759,967,896,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),990,(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def b2_22 : BandAny := BandAny.b3 13 12 0 0 674 12 25 38 [] [(9,408),(10,450),(11,402),(15,405),(16,402),(18,402),(19,397),(21,56),(22,442),(26,423),(27,47),(29,408),(30,402),(32,402),(33,400),(37,399),(39,397),(45,0)] [(8,93),(9,23),(11,17),(12,85),(15,21),(19,13),(21,56),(27,46),(36,38),(37,14),(39,13),(40,80),(45,0)] [(8,164),(11,0),(12,156),(20,140),(21,191),(27,181),(28,186),(34,139),(36,173),(39,56),(40,216),(44,173),(45,183)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),501,543,495,425,493,535,487,(-1),(-1),(-1)],[(-1),(-1),498,495,471,495,490,487,463,487,482,(-1),(-1)],[(-1),149,535,506,458,459,527,446,454,496,508,132,(-1)],[(-1),461,501,495,458,495,493,487,448,487,485,443,(-1)],[(-1),498,429,492,488,490,421,488,530,482,413,469,(-1)],[(-1),464,458,440,458,456,485,482,448,482,477,446,(-1)],[(-1),94,480,456,453,455,522,437,445,436,503,127,(-1)],[(-1),(-1),446,440,442,440,488,482,423,482,480,(-1),(-1)],[(-1),(-1),(-1),437,408,435,412,479,400,477,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),38,399,(-1),397,80,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def bands2 : List BandAny := [b2_0,b2_1,b2_2,b2_3,b2_4,b2_5,b2_6,b2_7,b2_8,b2_9,b2_10,b2_11,b2_12,b2_13,b2_14,b2_15,b2_16,b2_17,b2_18,b2_19,b2_20,b2_21,b2_22]
private def menus2 : List (List Nat) := [[],[9],[10],[9,11],[12],[],[13],[9,11,21],[10,16],[9,12,14],[],[],[22],[9,13,15],[],[9,11,17,21],[18],[],[19],[],[],[],[20],[],[12],[9,22],[10,16],[],[],[],[],[9,11,17,21],[],[9,18],[12,13],[],[],[9,19],[10,22],[],[],[],[],[],[],[9,20],[],[],[13]]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 4096 104540 rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - 4096 * (4 * (57192 + 1)) ≤ 104540)) = true := by rfl
private theorem ok_dm : checkDomMasks domL domMs = true := by rfl
private theorem ok_domL : domL.length = 49 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s2 : checkS2 pins 1 rows2 cols2 domL bands2 menus2 = true := by rfl
private theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < 1 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2
    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb
end C_46_38_ne10


private theorem forb_zero (ms : List Nat) (h : ms = List.replicate 49 0) (q : Delacorte7.Bij49) :
    ∀ i, i < 49 → (Delacorte7.nthD ms i 0).testBit (q.f i) = false := by
  rw [h]; intro i _
  have h0 : ∀ (n k : Nat), Delacorte7.nthD (List.replicate n 0) k 0 = 0 := by
    intro n; induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  rw [h0, Nat.zero_testBit]

private theorem forb_single (ms : List Nat) (k0 mask : Nat)
    (hsp : ∀ i, i < 49 → Delacorte7.nthD ms i 0 = if i == k0 then mask else 0)
    (q : Delacorte7.Bij49) (hm : mask.testBit (q.f k0) = false) :
    ∀ i, i < 49 → (Delacorte7.nthD ms i 0).testBit (q.f i) = false := by
  intro i hi
  rw [hsp i hi]
  by_cases h : i = k0
  · subst h; simp [hm]
  · simp [beq_false_of_ne h]

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32 h5 hne14
  apply Delacorte7Bridge.of_injective_bound g hinj
  intro q hq
  have q5  : q.f 5 = 4   := by simpa [h5] using hq 5
  have q11 : q.f 11 = 35 := by simpa [h11] using hq 11
  have q17 : q.f 17 = 43 := by simpa [h17] using hq 17
  have q19 : q.f 19 = 47 := by simpa [h19] using hq 19
  have q20 : q.f 20 = 5  := by simpa [h20] using hq 20
  have q21 : q.f 21 = 14 := by simpa [h21] using hq 21
  have q23 : q.f 23 = 48 := by simpa [h23] using hq 23
  have q27 : q.f 27 = 2  := by simpa [h27] using hq 27
  have q29 : q.f 29 = 13 := by simpa [h29] using hq 29
  have q32 : q.f 32 = 3  := by simpa [h32] using hq 32
  have q35 : q.f 35 = 6  := by simpa [h35] using hq 35
  have q39 : q.f 39 = 1  := by simpa [h39] using hq 39
  have q41 : q.f 41 = 42 := by simpa [h41] using hq 41
  have q43 : q.f 43 = 41 := by simpa [h43] using hq 43
  have q44 : q.f 44 = 7  := by simpa [h44] using hq 44
  have q47 : q.f 47 = 0  := by simpa [h47] using hq 47
  have hne14' : q.f 14 ≠ 44 := by
    intro heq
    have h1 : q.f 14 = 7 * (g 14).1.val + (g 14).2.val := hq 14
    rw [heq] at h1
    have hlt := (g 14).2.isLt
    exact hne14 (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  by_cases h14_45 : q.f 14 = 45
  · by_cases h10_38 : q.f 10 = 38
    · by_cases h45_12 : q.f 45 = 12
      · apply C_45_38_eq46.kill q _ (forb_zero _ rfl q)
        intro p hp; simp only [C_45_38_eq46.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · apply C_45_38_ne46.kill q _ (forb_single _ 45 (1 <<< 12) (by decide) q
          ((by decide : ∀ s, s < 49 → s ≠ 12 → ((1 <<< 12 : Nat)).testBit s = false) _ (q.flt 45 (by decide)) h45_12))
        intro p hp; simp only [C_45_38_ne46.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · apply C_45_ne11.kill q _ (forb_single _ 10 (1 <<< 38) (by decide) q
        ((by decide : ∀ s, s < 49 → s ≠ 38 → ((1 <<< 38 : Nat)).testBit s = false) _ (q.flt 10 (by decide)) h10_38))
      intro p hp; simp only [C_45_ne11.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · by_cases h14_46 : q.f 14 = 46
    · by_cases h10_38 : q.f 10 = 38
      · by_cases h9_28 : q.f 9 = 28
        · apply C_46_38_eq10.kill q _ (forb_zero _ rfl q)
          intro p hp; simp only [C_46_38_eq10.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · apply C_46_38_ne10.kill q _ (forb_single _ 9 (1 <<< 28) (by decide) q
            ((by decide : ∀ s, s < 49 → s ≠ 28 → ((1 <<< 28 : Nat)).testBit s = false) _ (q.flt 9 (by decide)) h9_28))
          intro p hp; simp only [C_46_38_ne10.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · apply C_46_ne11.kill q _ (forb_single _ 10 (1 <<< 38) (by decide) q
          ((by decide : ∀ s, s < 49 → s ≠ 38 → ((1 <<< 38 : Nat)).testBit s = false) _ (q.flt 10 (by decide)) h10_38))
        intro p hp; simp only [C_46_ne11.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · apply C_rest15.kill q _ (forb_single _ 14 ((1 <<< 44) ||| (1 <<< 45) ||| (1 <<< 46)) (by decide) q
        ((by decide : ∀ s, s < 49 → s ≠ 44 → s ≠ 45 → s ≠ 46 →
          (((1 <<< 44) ||| (1 <<< 45) ||| (1 <<< 46) : Nat)).testBit s = false) _ (q.flt 14 (by decide)) hne14' h14_45 h14_46))
      intro p hp; simp only [C_rest15.pins, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
