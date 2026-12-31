import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Exact single-certificate Stage-1 + Stage-2 Delacorte bound for n = 7 leaf
`oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`.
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

namespace CertL1
open Delacorte7
private abbrev pins : List (Nat × Nat) := [(11,35),(13,27),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)]
private def forbMs : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rows1 : List Int := [15160115,15897395,11584472,15381956,12579307,18354341,13949994,19412093,18121032,17543333,13354272,34291712,12604977,19611648,15180433,21538736,11362961,34717696,12251957,35143680,31309824,21790720,14104659,59277312,12579308,18001649,18038129,25722880,15160115,41959424,15160115,21235959,19052954,17441424,20666778,59867136,15160115,17877239,19131160,40255488,15160115,60456960,15160115,33439744,36421632,18842257,15160115,66355200,13949994]
private def cols1 : List Int := [0,0,0,(-2533949),(-450232),0,0,0,(-4395827),(-9498132),(-10954015),(-9493545),(-4351918),0,0,(-9450291),(-13554483),(-14357299),(-13544653),(-9493545),(-466616),(-2431713),(-10908140),(-14357299),(-15160115),(-14357299),(-10903552),0,(-336200),(-9372303),(-13554483),(-14357299),(-13534822),(-9403761),(-328663),0,(-4286382),(-9387049),(-10857677),(-9362801),(-4242473),0,0,0,(-93389),(-2111570),0,0,0]
private def b1_0 : Band1 := { d := 2, rate := 4096, bX := (-64), bY := (-66), free := [1,3,5,7,9,15,25,31,33,37,45], frozen := [47,23,35,41,11,17,19,29,39,27,43,21,13], rX := [[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0],[29496,24580,19664,14748,9832,4916,0]], rY := [[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0],[58980,49150,39320,29490,19660,9830,0]], pX := [[0],[29496,24580,19664,14748,9832,4916,0],[58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[147480,142564,137648,132732,127816,122900,117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[176976,172060,167144,162228,157312,152396,147480,142564,137648,132732,127816,122900,117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[206472,201556,196640,191724,186808,181892,176976,172060,167144,162228,157312,152396,147480,142564,137648,132732,127816,122900,117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[235968,231052,226136,221220,216304,211388,206472,201556,196640,191724,186808,181892,176976,172060,167144,162228,157312,152396,147480,142564,137648,132732,127816,122900,117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[265464,260548,255632,250716,245800,240884,235968,231052,226136,221220,216304,211388,206472,201556,196640,191724,186808,181892,176976,172060,167144,162228,157312,152396,147480,142564,137648,132732,127816,122900,117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[294960,290044,285128,280212,275296,270380,265464,260548,255632,250716,245800,240884,235968,231052,226136,221220,216304,211388,206472,201556,196640,191724,186808,181892,176976,172060,167144,162228,157312,152396,147480,142564,137648,132732,127816,122900,117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0],[324456,319540,314624,309708,304792,299876,294960,290044,285128,280212,275296,270380,265464,260548,255632,250716,245800,240884,235968,231052,226136,221220,216304,211388,206472,201556,196640,191724,186808,181892,176976,172060,167144,162228,157312,152396,147480,142564,137648,132732,127816,122900,117984,113068,108152,103236,98320,93404,88488,83572,78656,73740,68824,63908,58992,54076,49160,44244,39328,34412,29496,24580,19664,14748,9832,4916,0]], pY := [[0],[58980,49150,39320,29490,19660,9830,0],[117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[294900,285070,275240,265410,255580,245750,235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[353880,344050,334220,324390,314560,304730,294900,285070,275240,265410,255580,245750,235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[412860,403030,393200,383370,373540,363710,353880,344050,334220,324390,314560,304730,294900,285070,275240,265410,255580,245750,235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[471840,462010,452180,442350,432520,422690,412860,403030,393200,383370,373540,363710,353880,344050,334220,324390,314560,304730,294900,285070,275240,265410,255580,245750,235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[530820,520990,511160,501330,491500,481670,471840,462010,452180,442350,432520,422690,412860,403030,393200,383370,373540,363710,353880,344050,334220,324390,314560,304730,294900,285070,275240,265410,255580,245750,235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[589800,579970,570140,560310,550480,540650,530820,520990,511160,501330,491500,481670,471840,462010,452180,442350,432520,422690,412860,403030,393200,383370,373540,363710,353880,344050,334220,324390,314560,304730,294900,285070,275240,265410,255580,245750,235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0],[648780,638950,629120,619290,609460,599630,589800,579970,570140,560310,550480,540650,530820,520990,511160,501330,491500,481670,471840,462010,452180,442350,432520,422690,412860,403030,393200,383370,373540,363710,353880,344050,334220,324390,314560,304730,294900,285070,275240,265410,255580,245750,235920,226090,216260,206430,196600,186770,176940,167110,157280,147450,137620,127790,117960,108130,98300,88470,78640,68810,58980,49150,39320,29490,19660,9830,0]], mX := 167144, mY := 324390 }
private def b1_1 : Band1 := { d := 3, rate := 8192, bX := (-46), bY := (-48), free := [2,5,8,14,26,32,38], frozen := [47,23,35,41,11,17,44,29,20], rX := [[422379,2206925,2153185,2176123,2143355,2110587,0],[1278279,1245511,1212743,731709,698941,369295,0],[57672,170721,137953,105185,0,39649,6881],[0,1784545,3569090,4508221,5622988,5736038,5849088],[140574,253624,220856,0,82903,122552,89784],[344064,311296,278528,245760,24904,0,81920],[254607,117965,150733,163840,131072,98304,0]], rY := [[615055,2455961,2480865,2471034,2461204,2451374,0],[0,24904,49808,553452,560333,544604,540672],[72745,251003,4588,231342,0,211681,201851],[0,658637,1542062,1446707,1522402,690750,246088],[260833,251002,4587,231342,0,211681,201850],[647496,637666,0,16712,607519,562299,588514],[237022,227192,17804,206875,0,187870,155102]], pX := [[0],[422379,2206925,2153185,2176123,2143355,2110587,0],[1700658,3485204,3452436,3454402,3421634,3388866,3356098,3323330,2842296,2809528,2479882,2110587,0],[1758330,3542876,3655925,3623157,3625123,3592355,3559587,3526819,3494051,3461283,3428515,3395747,3362979,3330211,2849177,2816409,2486763,2117468,6881],[1758330,3542876,5327421,7111966,8051097,9165864,9278914,9391964,9505013,9472245,9474211,9441443,9408675,9375907,9343139,9310371,9277603,9244835,9212067,9179299,8698265,8665497,8335851,7966556,5855969],[1898904,3683450,5467995,7252540,8191671,9306438,9419488,9532538,9645588,9758637,9725869,9727835,9695067,9662299,9629531,9596763,9563995,9531227,9498459,9465691,9432923,9400155,9367387,9334619,9301851,9269083,8788049,8755281,8425635,8056340,5945753],[2242968,4027514,5812059,7596604,8535735,9650502,9763552,9876602,9989652,10102701,10069933,10071899,10039131,10006363,9973595,9940827,9908059,9875291,9842523,9809755,9776987,9744219,9711451,9678683,9645915,9613147,9580379,9547611,9514843,9416539,9383771,9351003,8869969,8837201,8507555,8138260,6027673],[2497575,4282121,6066666,7851211,8790342,9905109,10018159,10131209,10244259,10357308,10324540,10326506,10293738,10260970,10235739,10202971,10170203,10137435,10104667,10071899,10039131,10006363,9973595,9940827,9908059,9875291,9842523,9809755,9776987,9744219,9711451,9678683,9645915,9613147,9514843,9482075,9449307,9351003,8935505,8837201,8507555,8138260,6027673]], pY := [[0],[615055,2455961,2480865,2471034,2461204,2451374,0],[615055,2455961,2480865,2505769,3009413,3034317,3041198,3031367,3021537,3011707,3001876,2992046,540672],[687800,2528706,2706964,2731868,3082158,3260416,3285320,3292201,3282370,3272540,3262710,3252879,3243049,3233218,3223388,3213558,3203727,3193897,742523],[687800,2528706,3187343,4070768,4249026,4273930,4624220,4802478,4827382,4834263,4824432,4814603,4804772,4794942,4785112,4775281,4765451,4755620,4745790,4735960,4726129,4716299,3884647,3439985,988611],[948633,2789539,3448176,4331601,4509859,4534763,4885053,5063311,5088215,5095096,5085265,5075436,5065605,5055775,5045945,5036114,5026284,5016454,5006623,4996793,4986962,4977132,4967302,4957471,4947641,4937810,4927980,4918149,4086497,3641835,1190461],[1596129,3437035,4095672,4979097,5157355,5182259,5532549,5710807,5735711,5742592,5732762,5722932,5713102,5703271,5693441,5683611,5673780,5663950,5654120,5644289,5634459,5624628,5614798,5604968,5595137,5585307,5575476,5565646,5555816,5545985,5536155,5526324,5516494,5506663,4675011,4230349,1778975],[1833151,3674057,4332694,5216119,5394377,5419281,5769571,5947829,5972733,5979614,5969784,5959954,5950124,5940294,5930463,5920633,5910803,5900972,5891142,5881312,5871481,5861651,5851820,5841990,5832160,5822329,5812499,5802668,5792838,5783008,5773177,5763347,5753516,5743686,5733855,5724025,5714194,5704364,5694533,5661765,4830113,4385451,1934077]], mX := 9940827, mY := 5832160 }
private def b1_2 : Band1 := { d := 4, rate := 8192, bX := (-28), bY := (-20), free := [3,7,15,31], frozen := [47,23,35,11,19,39,27,43], rX := [[392888,924713,957481,830996,889324,833290,0],[32768,0,32768,65536,32768,65536,24248],[0,32768,564593,70779,564593,531825,564593],[0,288686,820511,603914,820511,787743,820511]], rY := [[448266,988282,1073807,1003356,1088880,1070858,0],[0,85524,171049,282132,367657,544276,629801],[305070,0,930611,906035,1114440,768410,1376584],[0,46858,977470,952894,1161298,815268,1423442]], pX := [[0],[392888,924713,957481,830996,889324,833290,0],[425656,957481,990249,957481,990249,1023017,990249,1023017,981729,954860,913572,857538,24248],[425656,957481,990249,1522074,1554842,1522074,1554842,1587610,1554842,1587610,1554842,1587610,1554842,1587610,1546322,1519453,1478165,1422131,588841],[425656,957481,1246167,1777992,1810760,2342585,2375353,2342585,2375353,2408121,2375353,2408121,2375353,2408121,2375353,2408121,2375353,2408121,2375353,2408121,2366833,2339964,2298676,2242642,1409352]], pY := [[0],[448266,988282,1073807,1003356,1088880,1070858,0],[448266,988282,1073807,1159331,1270414,1355939,1532558,1618083,1703608,1633157,1718681,1700659,629801],[753336,1293352,1378877,1918893,2004418,2102722,2201025,2364866,2463169,2548694,2646998,2732523,2909142,2994667,3080192,3009741,3095265,3077243,2006385],[753336,1293352,1730806,2270822,2356347,2896363,2981888,3080192,3178495,3342336,3440639,3526164,3624468,3788308,3886612,3972137,4070440,4155965,4332584,4418109,4503634,4433183,4518707,4500685,3429827]], mX := 2375353, mY := 3493396 }
private def b1_3 : Band1 := { d := 5, rate := 16384, bX := (-38), bY := (-30), free := [4,9,14,24,34], frozen := [44,19,29,39], rX := [[422380,1879245,1813709,1831076,1765540,1782907,0],[0,500040,434504,1370358,1524367,1458831,1179976],[295239,0,247070,181534,198901,133365,287375],[422380,1879245,1813709,1831076,1757676,1782907,0],[18350,0,237240,171704,189071,123535,140902]], rY := [[555090,2068317,2002781,2066023,1998193,2063729,0],[1614152,1548616,1483080,1135412,650773,65536,0],[207094,141558,204800,139264,131072,65536,0],[555090,2068316,2002780,2066023,1998193,2063729,0],[149750,84214,69141,10486,0,8192,71435]], pX := [[0],[422380,1879245,1813709,1831076,1765540,1782907,0],[422380,1879245,2379285,2313749,3249603,3403612,3338076,3355443,3289907,3307274,3241738,2962883,1179976],[717619,2174484,2674524,2608988,3544842,3698851,3633315,3650682,3585146,3602513,3536978,3690987,3625451,3642818,3577282,3594649,3529113,3250258,1467351],[1139999,2596864,4053729,4553769,4488233,5424087,5578096,5512560,5529927,5464391,5481758,5416223,5570232,5504696,5522063,5456527,5473894,5408358,5425725,5360189,5377556,5312020,5033165,3250258,1467351],[1158349,2615214,4072079,4572119,4553769,5442437,5596446,5661327,5815336,5749800,5767167,5701631,5718998,5653463,5807472,5741936,5759303,5693767,5711134,5645598,5662965,5597429,5614796,5549260,5566627,5501091,5518458,5452922,5174067,3391160,1608253]], pY := [[0],[555090,2068317,2002781,2066023,1998193,2063729,0],[2169242,3682469,3616933,3680175,3614639,3677881,3612345,3546809,3199141,2714502,2129265,2063729,0],[2376336,3889563,3824027,3887269,3821733,3884975,3819439,3882681,3817145,3808953,3743417,3677881,3612345,3546809,3199141,2714502,2129265,2063729,0],[2931426,4444653,5957879,5892343,5955586,5890050,5953292,5887756,5950998,5885462,5948704,5883168,5946410,5880874,5872682,5807146,5741610,5676074,5610538,5262870,4778231,4192994,4127458,2063729,0],[3081176,4594403,6107629,6042093,6105336,6039800,6103042,6037506,6100748,6035212,6098454,6032918,6096160,6030624,6022433,5956897,6020139,5954603,6017845,5952309,5944117,5878581,5813045,5747509,5681973,5334305,4849666,4264429,4198893,2135164,71435]], mX := 5645598, mY := 5956897 }
private def b1_4 : Band1 := { d := 6, rate := 8192, bX := 0, bY := (-10), free := [5], frozen := [47,23,35,41,11,17,29], rX := [[0,32768,131072,294912,524288,819200,1179648]], rY := [[819200,524288,294912,131072,32768,0,32768]], pX := [[0],[0,32768,131072,294912,524288,819200,1179648]], pY := [[0],[819200,524288,294912,131072,32768,0,32768]], mX := 0, mY := 0 }
private def b1_5 : Band1 := { d := 7, rate := 24576, bX := (-24), bY := (-16), free := [6,34,48], frozen := [41,20,27,13], rX := [[422380,1470956,1426064,1381171,1336279,1291387,0],[572785,277873,179569,121897,89785,44893,0],[422380,1422131,1426063,1381171,1336279,1291387,0]], rY := [[519045,1540751,1600389,1580073,1576141,1572208,0],[48497,13108,24249,20317,0,45220,119276],[519045,1540751,1600389,1580073,1576140,1572208,0]], pX := [[0],[422380,1470956,1426064,1381171,1336279,1291387,0],[995165,2043741,1998849,1953956,1909064,1864172,1569260,1470957,1426064,1381172,1336280,1291387,0],[1417545,2466121,3465872,3469804,3424912,3380020,3335128,3290236,3245343,3200451,3155559,2860647,2762344,2717451,2672559,2627667,2582774,1291387,0]], pY := [[0],[519045,1540751,1600389,1580073,1576141,1572208,0],[567542,1589248,1648886,1628570,1624638,1620706,1600390,1660027,1719665,1699349,1695417,1691484,119276],[1086587,2108293,3129999,3189637,3249275,3228959,3225027,3221095,3200779,3260416,3320054,3299738,3295806,3291873,3271557,3267625,3263692,1691484,119276]], mX := 2762344, mY := 3200779 }
private def b1_6 : Band1 := { d := 8, rate := 16384, bX := (-24), bY := (-22), free := [7,15,31], frozen := [47,23,39], rX := [[384369,220856,183173,193659,118292,65536,0],[128451,318833,256246,190710,128123,62587,0],[384369,318833,256246,190710,128123,62587,0]], rY := [[528875,463339,271319,205783,28836,0,13763],[454164,388628,323092,131072,65536,0,65536],[528876,388628,323092,131072,65536,0,65536]], pX := [[0],[384369,220856,183173,193659,118292,65536,0],[512820,703202,640615,575079,512492,449905,384369,321782,256246,193659,128123,65536,0],[897189,1087571,1024984,959448,896861,834274,768738,706151,640615,578028,512492,449905,384369,321782,256246,193659,128123,65536,0]], pY := [[0],[528875,463339,271319,205783,28836,0,13763],[983039,917503,851967,786431,594411,528875,594411,528875,336855,271319,94372,65536,79299],[1511915,1446379,1380843,1315307,1175059,1109523,1123287,1057751,917503,851967,659947,594412,659947,594411,402391,336855,159908,131072,144835]], mX := 384369, mY := 594412 }
private def b1_7 : Band1 := { d := 9, rate := 24576, bX := (-16), bY := (-16), free := [8,26], frozen := [35,17,44], rX := [[491520,196608,98304,0,98304,218235,119931],[491520,196608,98304,0,98304,218235,119931]], rY := [[500367,205455,98304,0,98304,200868,93716],[500368,205456,98304,0,98304,200868,93717]], pX := [[0],[491520,196608,98304,0,98304,218235,119931],[983040,688128,589824,491520,589824,709755,611451,316539,218235,316539,436470,338166,239862]], pY := [[0],[500367,205455,98304,0,98304,200868,93716],[1000735,705823,598672,500368,598672,701236,594084,299172,200868,299172,401736,294585,187433]], mX := 218235, mY := 200868 }
private def b1_8 : Band1 := { d := 10, rate := 16384, bX := (-10), bY := 0, free := [9], frozen := [19,29,39], rX := [[1638400,1048576,589824,262144,65536,0,65536]], rY := [[0,65536,262144,589824,1048576,1638400,2359296]], pX := [[0],[1638400,1048576,589824,262144,65536,0,65536]], pY := [[0],[0,65536,262144,589824,1048576,1638400,2359296]], mX := 0, mY := 0 }
private def b1_9 : Band1 := { d := 11, rate := 40960, bX := (-10), bY := (-12), free := [10,32], frozen := [43,21], rX := [[422379,1566310,1694105,1681981,1604321,1455226,0],[238879,89784,12124,0,127795,291635,783155]], rY := [[519045,1704591,1868431,1880883,1899889,1736049,0],[327680,163840,0,19006,31458,195298,359138]], pX := [[0],[422379,1566310,1694105,1681981,1604321,1455226,0],[661258,1805189,1932984,1920860,1843200,1694105,1857945,2349465,2477260,2465136,2387476,2238381,783155]], pY := [[0],[519045,1704591,1868431,1880883,1899889,1736049,0],[846725,2032271,2196111,2208563,2227569,2063729,1899889,2063729,2227569,2240021,2259027,2095187,359138]], mX := 1694105, mY := 1899889 }
private def b1_10 : Band1 := { d := 12, rate := 16384, bX := (-2), bY := 0, free := [], frozen := [47,23,35,11], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-65536), mY := 0 }
private def b1_11 : Band1 := { d := 13, rate := 49152, bX := (-18), bY := (-18), free := [12,25,38], frozen := [], rX := [[422379,1879244,1788040,1741073,1710052,1782907,0],[392888,361868,150842,223696,70888,272083,0],[193659,162639,115672,24467,0,72855,25887]], rY := [[619425,2132651,2044833,2040354,2005074,2128063,0],[205346,245432,0,153136,15073,240845,153027],[127577,92297,87819,0,40086,87709,83231]], pX := [[0],[422379,1879244,1788040,1741073,1710052,1782907,0],[815267,2272132,2241112,2149908,2102941,2175795,2151327,2060123,2013156,1982135,2054990,1782907,0],[1008926,2465791,2434771,2403751,2356784,2369454,2344987,2313967,2266999,2175796,2248650,2224182,2177214,2086011,2054990,2127845,2080877,1808794,25887]], pY := [[0],[619425,2132651,2044833,2040354,2005074,2128063,0],[824771,2337997,2378083,2290265,2285787,2333409,2373496,2285678,2281199,2245919,2368908,2281090,153027],[952348,2465574,2505660,2470380,2465902,2460986,2501073,2465793,2461315,2373497,2496485,2461205,2456727,2368909,2408994,2456617,2452139,2364321,236258]], mX := 2175796, mY := 2373497 }
private def b1_12 : Band1 := { d := 14, rate := 24576, bX := 0, bY := (-2), free := [], frozen := [41,27,13], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-98304) }
private def b1_13 : Band1 := { d := 15, rate := 32768, bX := (-14), bY := (-6), free := [14], frozen := [44,29], rX := [[6291456,4587520,3145728,1966080,1048576,393216,0]], rY := [[1179648,524288,131072,0,131072,524288,1179648]], pX := [[0],[6291456,4587520,3145728,1966080,1048576,393216,0]], pY := [[0],[1179648,524288,131072,0,131072,524288,1179648]], mX := (-131072), mY := 0 }
private def b1_14 : Band1 := { d := 16, rate := 32768, bX := (-18), bY := (-18), free := [15,31], frozen := [47], rX := [[1179648,524288,131072,0,131072,191693,322765],[1179648,524288,131072,0,131072,191693,322765]], rY := [[1179648,524288,131072,0,131072,139919,270991],[1179648,524288,131072,0,131072,139919,270991]], pX := [[0],[1179648,524288,131072,0,131072,191693,322765],[2359296,1703936,1310720,1179648,1310720,1371341,1502413,847053,453837,322765,453837,514458,645530]], pY := [[0],[1179648,524288,131072,0,131072,139919,270991],[2359296,1703936,1310720,1179648,1310720,1319567,1450639,795279,402063,270991,402063,410910,541982]], mX := 322765, mY := 270991 }
private def b1_15 : Band1 := { d := 17, rate := 65536, bX := (-12), bY := (-12), free := [16,33], frozen := [], rX := [[422379,2221670,2374697,2505441,2296709,2110586,0],[445317,394855,208732,0,130744,283771,545915]], rY := [[507248,2348155,2549022,2692546,2544435,2420900,0],[399442,342753,219218,71107,214631,415498,0]], pX := [[0],[422379,2221670,2374697,2505441,2296709,2110586,0],[867696,2666987,2820014,2950758,2900296,2714173,2505441,2767585,2920612,3051356,2842624,2656501,545915]], pY := [[0],[507248,2348155,2549022,2692546,2544435,2420900,0],[906690,2747597,2948464,3091988,3035299,2911764,2763653,2964520,3108044,2959933,2836398,2420900,0]], mX := 2505441, mY := 2763653 }
private def b1_16 : Band1 := { d := 18, rate := 24576, bX := 0, bY := 2, free := [], frozen := [35,17], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-98304) }
private def b1_17 : Band1 := { d := 19, rate := 73728, bX := (-12), bY := (-12), free := [18,37], frozen := [], rX := [[422379,1893990,2141061,2206269,2063073,1782906,0],[670433,423363,143196,0,65208,312279,607191]], rY := [[507248,2020474,2315386,2393374,2310799,2063728,0],[553451,329646,82575,0,77988,372900,285081]], pX := [[0],[422379,1893990,2141061,2206269,2063073,1782906,0],[1092812,2564423,2811494,2876702,2733506,2486436,2206269,2501181,2748252,2813460,2670264,2390097,607191]], pY := [[0],[507248,2020474,2315386,2393374,2310799,2063728,0],[1060699,2573925,2868837,2946825,2864250,2640445,2393374,2688286,2766274,2683699,2595880,2348809,285081]], mX := 2206269, mY := 2393374 }
private def b1_18 : Band1 := { d := 21, rate := 49152, bX := 0, bY := (-2), free := [], frozen := [41,20], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := 0, mY := (-196608) }
private def b1_19 : Band1 := { d := 22, rate := 40960, bX := 2, bY := 0, free := [], frozen := [43,21], rX := [], rY := [], pX := [[0]], pY := [[0]], mX := (-163840), mY := 0 }
private def b1_20 : Band1 := { d := 23, rate := 90112, bX := (-12), bY := (-12), free := [22,45], frozen := [], rX := [[422379,1238630,1599078,1556480,1509294,1127546,0],[831980,450232,89784,42598,0,360448,720896]], rY := [[483984,1412956,1773404,1720320,1768817,1408369,0],[725483,365035,4587,53084,0,360448,684195]], pX := [[0],[422379,1238630,1599078,1556480,1509294,1127546,0],[1254359,2070610,2431058,2388460,2341274,1959526,1599078,1959526,2319974,2277376,2230190,1848442,720896]], pY := [[0],[483984,1412956,1773404,1720320,1768817,1408369,0],[1209467,2138439,2498887,2445803,2494300,2133852,1773404,2133852,2457599,2404515,2453012,2092564,684195]], mX := 1599078, mY := 1773404 }
private def bands1 : List Band1 := [b1_0,b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12,b1_13,b1_14,b1_15,b1_16,b1_17,b1_18,b1_19,b1_20]
private def menus1 : List (List (Nat × Nat)) := [[],[(0,0)],[(1,0)],[(0,1),(2,0)],[(3,0)],[(0,2),(1,1),(4,0)],[(5,0)],[(0,3),(2,1),(6,0)],[(1,2),(7,0)],[(0,4),(3,1),(8,0)],[(9,0)],[],[(11,0)],[],[(1,3),(3,2),(13,0)],[(0,5),(2,2),(6,1),(14,0)],[(15,0)],[],[(17,0)],[],[],[],[(20,0)],[],[(3,3)],[(0,6),(11,1)],[(1,4),(7,1)],[],[],[],[],[(0,7),(2,3),(6,2),(14,1)],[(1,5),(9,1)],[(0,8),(15,1)],[(3,4),(5,1)],[],[],[(0,9),(17,1)],[(1,6),(11,2)],[],[],[],[],[],[],[(0,10),(20,1)],[],[],[(5,2)]]
private def domMs : List Nat := [7575371776,5369036800,36177658613256,36172826447368,36178195484168,18777600168216,36172826447368,124330984870168,125026501139224,124313805000984,36172826447368,34359738368,36178195484168,134217728,124330984870168,124330716434712,36178195484168,8796093022208,36172826447368,140737488355328,32,16384,36172826447368,281474976710656,36178195484168,54658562824984,125026501139224,4,7575371776,8192,7575371776,124330984870168,54099679646480,2156685463304,124330984870168,64,7575371776,1881736256264,124330984870168,2,7575371776,4398046511104,7575371776,2199023255552,128,1185682559256,7575371776,1,36172826447368]
private def domL : List (List Nat) := [[16,17,18,23,24,25,30,31,32],[16,18,30,32],[3,9,10,11,15,16,18,19,20,21,22,26,30,32,33,34,37,38,39,45],[3,9,10,11,15,19,20,21,22,26,29,33,34,37,38,39,45],[3,9,10,11,15,16,18,19,20,21,22,26,29,30,32,33,34,37,38,39,45],[3,4,8,12,20,21,34,36,40,44],[3,9,10,11,15,19,20,21,22,26,29,33,34,37,38,39,45],[3,4,8,12,20,21,28,34,36,40,44,45,46],[3,4,8,9,11,12,20,21,33,34,36,37,39,40,44,45,46],[3,4,8,12,20,21,28,36,40,44,45,46],[3,9,10,11,15,19,20,21,22,26,29,33,34,37,38,39,45],[35],[3,9,10,11,15,16,18,19,20,21,22,26,29,30,32,33,34,37,38,39,45],[27],[3,4,8,12,20,21,28,34,36,40,44,45,46],[3,4,8,12,20,21,34,36,40,44,45,46],[3,9,10,11,15,16,18,19,20,21,22,26,29,30,32,33,34,37,38,39,45],[43],[3,9,10,11,15,19,20,21,22,26,29,33,34,37,38,39,45],[47],[5],[14],[3,9,10,11,15,19,20,21,22,26,29,33,34,37,38,39,45],[48],[3,9,10,11,15,16,18,19,20,21,22,26,29,30,32,33,34,37,38,39,45],[3,4,8,9,11,12,15,19,20,21,28,29,33,34,36,37,39,40,44,45],[3,4,8,9,11,12,20,21,33,34,36,37,39,40,44,45,46],[2],[16,17,18,23,24,25,30,31,32],[13],[16,17,18,23,24,25,30,31,32],[3,4,8,12,20,21,28,34,36,40,44,45,46],[4,8,9,12,20,21,28,34,36,37,40,44,45],[3,8,9,10,11,15,19,20,21,22,26,29,33,34,36,37,38,39,40],[3,4,8,12,20,21,28,34,36,40,44,45,46],[6],[16,17,18,23,24,25,30,31,32],[3,8,9,11,12,15,19,20,21,29,33,34,36,37,39,40],[3,4,8,12,20,21,28,34,36,40,44,45,46],[1],[16,17,18,23,24,25,30,31,32],[42],[16,17,18,23,24,25,30,31,32],[41],[7],[3,4,8,12,20,21,28,34,36,40],[16,17,18,23,24,25,30,31,32],[0],[3,9,10,11,15,19,20,21,22,26,29,33,34,37,38,39,45]]
private def rows2 : List Int := [16563,19555,1681,16922,5674,26626,16781,32366,25658,24971,15377,133952,12839,76608,17716,36766,10257,135616,12817,137280,122304,85120,17937,231552,5675,26895,26573,100480,16563,163904,16563,38960,30879,25602,37618,233856,16563,28163,31507,157248,16563,236160,16563,130624,142272,32758,16563,259200,16658]
private def cols2 : List Int := [0,0,0,33164,41248,0,0,0,25953,5793,(-90),5574,26125,0,0,6029,(-10291),(-13427),(-10291),5490,41327,33844,192,(-13427),(-16563),(-13427),0,0,41982,6285,(-10291),(-13427),(-10270),5905,41583,0,26410,6170,262,5993,26190,0,0,0,42788,34745,43357,0,0]
private def b2_0 : BandAny := BandAny.b0 12 64 (-2) 0 [11,23,35,47]
private def b2_1 : BandAny := BandAny.b0 14 96 0 (-2) [13,27,41]
private def b2_2 : BandAny := BandAny.b0 18 96 0 2 [17,35]
private def b2_3 : BandAny := BandAny.b0 20 128 0 0 [19,39]
private def b2_4 : BandAny := BandAny.b0 21 192 0 (-2) [20,41]
private def b2_5 : BandAny := BandAny.b0 22 160 2 0 [21,43]
private def b2_6 : BandAny := BandAny.b0 24 128 0 0 [23,47]
private def b2_7 : BandAny := BandAny.b1 2 16 (-64) (-66) [1,3,5,7,9,15,25,31,33,37,45] [47,23,35,41,11,17,19,29,39,27,43,21,13] [[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0],[60,50,40,30,20,10,0]] [[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0],[120,100,80,60,40,20,0]] [[0],[60,50,40,30,20,10,0],[120,110,100,90,80,70,60,50,40,30,20,10,0],[180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[300,290,280,270,260,250,240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[360,350,340,330,320,310,300,290,280,270,260,250,240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[420,410,400,390,380,370,360,350,340,330,320,310,300,290,280,270,260,250,240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[480,470,460,450,440,430,420,410,400,390,380,370,360,350,340,330,320,310,300,290,280,270,260,250,240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[540,530,520,510,500,490,480,470,460,450,440,430,420,410,400,390,380,370,360,350,340,330,320,310,300,290,280,270,260,250,240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[600,590,580,570,560,550,540,530,520,510,500,490,480,470,460,450,440,430,420,410,400,390,380,370,360,350,340,330,320,310,300,290,280,270,260,250,240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0],[660,650,640,630,620,610,600,590,580,570,560,550,540,530,520,510,500,490,480,470,460,450,440,430,420,410,400,390,380,370,360,350,340,330,320,310,300,290,280,270,260,250,240,230,220,210,200,190,180,170,160,150,140,130,120,110,100,90,80,70,60,50,40,30,20,10,0]] [[0],[120,100,80,60,40,20,0],[240,220,200,180,160,140,120,100,80,60,40,20,0],[360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[600,580,560,540,520,500,480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[720,700,680,660,640,620,600,580,560,540,520,500,480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[840,820,800,780,760,740,720,700,680,660,640,620,600,580,560,540,520,500,480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[960,940,920,900,880,860,840,820,800,780,760,740,720,700,680,660,640,620,600,580,560,540,520,500,480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[1080,1060,1040,1020,1000,980,960,940,920,900,880,860,840,820,800,780,760,740,720,700,680,660,640,620,600,580,560,540,520,500,480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[1200,1180,1160,1140,1120,1100,1080,1060,1040,1020,1000,980,960,940,920,900,880,860,840,820,800,780,760,740,720,700,680,660,640,620,600,580,560,540,520,500,480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0],[1320,1300,1280,1260,1240,1220,1200,1180,1160,1140,1120,1100,1080,1060,1040,1020,1000,980,960,940,920,900,880,860,840,820,800,780,760,740,720,700,680,660,640,620,600,580,560,540,520,500,480,460,440,420,400,380,360,340,320,300,280,260,240,220,200,180,160,140,120,100,80,60,40,20,0]] 340 660
private def b2_8 : BandAny := BandAny.b1 3 32 (-46) (-48) [2,5,8,14,26,32,38] [47,23,35,41,11,17,44,29,20] [[1581,8915,8833,8940,8812,8563,0],[5350,5101,4973,4724,3202,2006,0],[0,1195,946,818,690,562,434],[0,1195,6305,7500,11920,13115,13222],[677,1872,1623,0,1367,1239,1111],[2176,2048,1800,1672,763,1196,0],[889,761,633,505,256,128,0]] [[2191,9923,10166,10230,10145,10115,0],[0,1946,2189,3926,3990,3905,3839],[0,1736,1651,1677,1591,1562,1476],[56,0,3739,3526,3624,1561,1476],[577,820,131,760,0,645,560],[1532,1527,0,267,1327,975,1267],[345,246,118,145,17,85,0]] [[0],[1581,8915,8833,8940,8812,8563,0],[6931,14265,14183,14290,14162,13913,13785,13536,13287,11765,10569,8563,0],[6931,14265,15460,15378,15485,15357,15108,14980,14852,14724,14596,14347,14219,13970,13721,12199,11003,8997,434],[6931,14265,15460,20570,21765,26185,27380,28575,28682,28600,28707,28579,28330,28202,28074,27946,27818,27569,27441,27192,26943,25421,24225,22219,13656],[7608,14942,16137,21247,22442,26862,28057,29252,30447,30554,30472,30579,30451,30202,30074,29946,29818,29690,29441,29313,29185,29057,28929,28680,28552,28303,28054,26532,25336,23330,14767],[9784,17118,18313,23423,24618,29038,30233,31428,32623,32730,32648,32755,32627,32499,32251,32123,31994,31866,31738,31490,31362,31233,31105,30977,30729,30601,30352,30224,29975,29748,29499,29250,28054,26532,25336,23330,14767],[10673,18007,19202,24312,25507,29927,31122,32317,33512,33619,33537,33644,33516,33388,33260,33132,33004,32756,32628,32499,32371,32243,31995,31867,31738,31610,31482,31234,31106,30977,30729,30601,30352,30224,29975,29748,29499,29250,28054,26532,25336,23330,14767]] [[0],[2191,9923,10166,10230,10145,10115,0],[2191,9923,11869,12112,13849,14092,14156,14220,14135,14105,14020,13954,3839],[2191,9923,11869,13605,13849,15585,15828,15892,15956,15871,15897,15812,15782,15697,15667,15582,15516,15430,5315],[2247,9979,11925,13662,15608,17344,17588,19324,19567,19631,19695,19610,19636,19551,19521,19436,19406,19321,19291,19206,19140,19054,16992,16906,6791],[2824,10556,12502,14239,16185,17921,18165,19901,20144,20387,20451,20515,20430,20456,20371,20396,20311,20281,20196,20166,20081,20051,19966,19936,19851,19785,19700,19614,17552,17466,7351],[4356,12088,14034,15771,17717,19453,19697,21433,21676,21919,21983,22047,22042,21988,21983,21928,21923,21838,21808,21723,21693,21663,21578,21548,21463,21433,21348,21318,21233,21203,21118,21052,20967,20881,18819,18733,8618],[4701,12433,14379,16116,18062,19798,20042,21778,22021,22264,22328,22392,22387,22333,22328,22273,22268,22183,22153,22068,22038,22008,21923,21893,21808,21778,21748,21663,21633,21548,21518,21433,21403,21318,21288,21203,21137,21052,20967,20881,18819,18733,8618]] 31867 21808
private def b2_9 : BandAny := BandAny.b1 4 32 (-28) (-20) [3,7,15,31] [47,23,35,11,19,39,27,43] [[1519,3769,3796,3436,3561,3433,0],[705,598,470,363,235,128,0],[2879,2772,2799,0,2564,2436,2329],[706,578,470,342,235,107,0]] [[1521,4153,4428,4149,4688,4776,0],[0,384,659,1043,1683,2067,2341],[0,384,1024,1298,1682,2066,2706],[0,384,1024,1298,1682,2066,2706]] [[0],[1519,3769,3796,3436,3561,3433,0],[2224,4474,4501,4394,4266,4159,4031,3924,3796,3689,3561,3433,0],[5103,7353,7380,7273,7300,7193,7065,6958,6830,6723,6595,6488,6360,6253,6125,6018,5890,5762,2329],[5809,8059,8086,7979,8006,7899,7771,7664,7536,7429,7301,7194,7066,6959,6831,6724,6596,6488,6360,6253,6125,6018,5890,5762,2329]] [[0],[1521,4153,4428,4149,4688,4776,0],[1521,4153,4537,4812,5196,5836,6220,6495,6769,6755,7029,7117,2341],[1521,4153,4537,5177,5561,5836,6220,6860,7244,7519,7902,8542,8926,9201,9475,9461,9735,9823,5047],[1521,4153,4537,5177,5561,6201,6585,6860,7244,7884,8268,8543,8926,9566,9950,10225,10608,11248,11632,11907,12181,12167,12441,12529,7753]] 6831 8415
private def b2_10 : BandAny := BandAny.b1 5 64 (-38) (-30) [4,9,14,24,34] [44,19,29,39] [[1581,7635,7399,7449,7212,7283,0],[0,967,2147,4244,4884,4648,4698],[0,4598,6695,8792,8842,8606,9246],[1581,7635,7399,7449,7212,7283,0],[464,227,361,166,237,0,50]] [[1993,8445,8285,8541,8381,8637,0],[7767,7607,6186,5043,3187,1766,0],[1020,2762,3018,2762,2564,1421,0],[1992,8444,8284,8540,8316,8636,0],[632,434,178,0,256,115,371]] [[0],[1581,7635,7399,7449,7212,7283,0],[1581,7635,8602,9782,11879,12519,12283,12333,12097,12167,11931,11981,4698],[1581,7635,12233,14330,16427,17394,18574,20671,21311,21361,21125,21765,21529,21579,21343,21413,21177,21227,13944],[3162,9216,15270,19868,21965,24062,25029,26209,28306,28946,28996,28760,29400,29164,29214,28978,29048,28812,28862,28626,28696,28460,28510,21227,13944],[3626,9680,15734,20332,22429,24526,25493,26673,28770,29410,29460,29307,29864,29628,29761,29566,29637,29401,29451,29215,29285,29049,29099,28863,28933,28697,28747,28510,28560,21277,13994]] [[0],[1993,8445,8285,8541,8381,8637,0],[9760,16212,16052,16308,16148,16404,16244,14823,13680,11824,10403,8637,0],[10780,17232,18974,19230,19070,19326,19166,19422,19262,19006,18808,17665,16244,15101,13680,11824,10403,8637,0],[12772,19224,25676,27418,27674,27514,27770,27610,27866,27706,27962,27802,28058,27898,27642,27444,26301,24880,23737,22316,20460,19039,17273,8637,0],[13404,19856,26308,28050,28306,28146,28402,28242,28498,28338,28594,28434,28690,28530,28332,28077,28333,28173,28429,28269,28013,27815,26672,25251,24108,22687,20831,19410,17644,9008,371]] 29215 28077
private def b2_11 : BandAny := BandAny.b1 6 32 0 (-10) [5] [47,23,35,41,11,17,29] [[0,128,512,1152,2048,3200,4608]] [[3200,2048,1152,512,128,0,128]] [[0],[0,128,512,1152,2048,3200,4608]] [[0],[3200,2048,1152,512,128,0,128]] 0 0
private def b2_12 : BandAny := BandAny.b1 10 64 (-10) 0 [9] [19,29,39] [[6400,4096,2304,1024,256,0,256]] [[0,256,1024,2304,4096,6400,9216]] [[0],[6400,4096,2304,1024,256,0,256]] [[0],[0,256,1024,2304,4096,6400,9216]] 0 0
private def b2_13 : BandAny := BandAny.b1 15 128 (-14) (-6) [14] [44,29] [[24576,17920,12288,7680,4096,1536,0]] [[4608,2048,512,0,512,2048,4608]] [[0],[24576,17920,12288,7680,4096,1536,0]] [[0],[4608,2048,512,0,512,2048,4608]] (-512) 0
private def b2_14 : BandAny := BandAny.b2 9 96 (-4) (-4) 2656 8 26 [35,17,44] [(3,3438),(4,2543),(8,2290),(9,1223),(11,1502),(12,2293),(20,1633),(21,3618),(33,1708),(34,1633),(36,2466),(37,1479),(39,1716),(40,2860),(44,509),(45,1423),(46,0)] [(3,2763),(4,2542),(8,1615),(9,1152),(11,1502),(12,1617),(20,958),(21,2943),(33,1030),(34,958),(36,1791),(37,1407),(39,1716),(40,2185),(44,437),(45,747),(46,0)]
private def b2_15 : BandAny := BandAny.b2 11 160 2 0 8743 10 32 [43,21] [(3,2723),(9,7310),(10,7497),(11,7529),(15,7074),(19,7613),(20,256),(21,2043),(22,7215),(26,7407),(29,6818),(33,7198),(34,0),(37,6933),(38,7145),(39,7110),(45,1142)] [(4,1810),(8,1545),(9,0),(12,1925),(20,2168),(21,1770),(28,2285),(34,2949),(36,1941),(37,475),(40,2713),(44,3774),(45,3806)]
private def b2_16 : BandAny := BandAny.b2 16 128 (-6) (-6) 535 15 31 [47] [(3,6679),(4,5143),(8,8215),(12,2071),(20,1047),(21,6144),(34,1047),(36,1536),(40,1536),(44,512),(45,0),(46,512)] [(3,6679),(4,5143),(8,8215),(12,2071),(20,1047),(21,6144),(28,4608),(34,1047),(36,1536),(40,1536),(44,512),(45,0),(46,512)]
private def b2_17 : BandAny := BandAny.b2 17 256 0 0 11829 16 33 [] [(3,3235),(9,9870),(10,10569),(11,10089),(15,9634),(16,10402),(18,10402),(19,10173),(20,256),(21,2555),(22,10287),(26,10479),(29,9378),(30,10402),(32,10381),(33,9758),(34,0),(37,9493),(38,10217),(39,9670),(45,1654)] [(3,1595),(8,2055),(9,2076),(10,1260),(11,2336),(15,1829),(19,2451),(20,235),(21,884),(22,956),(26,1232),(29,1594),(33,2057),(34,0),(36,1639),(37,1740),(38,949),(39,1959),(40,1942)]
private def b2_18 : BandAny := BandAny.b2 19 288 0 0 9269 18 37 [] [(3,2979),(9,8590),(10,9033),(11,8809),(15,8354),(19,8893),(20,256),(21,2299),(22,8751),(26,8943),(29,8098),(33,8478),(34,0),(37,8213),(38,8681),(39,8390),(45,1398)] [(3,1339),(8,1542),(9,796),(11,1056),(12,1453),(15,549),(19,1171),(20,235),(21,628),(29,313),(33,777),(34,0),(36,1127),(37,460),(39,679),(40,1430)]
private def b2_19 : BandAny := BandAny.b2 23 352 0 0 5553 22 45 [] [(3,2467),(9,6030),(10,5961),(11,6249),(15,5794),(19,6333),(20,256),(21,1787),(22,5679),(26,5871),(29,5538),(33,5918),(34,0),(37,5653),(38,5609),(39,5830),(45,886)] [(3,1351),(4,776),(8,1043),(12,954),(20,760),(21,640),(28,0),(34,524),(36,628),(40,930)]
private def b2_20 : BandAny := BandAny.b3 7 96 (-6) 2 13704 6 34 48 [41,20,27,13] [(3,2471),(9,6546),(10,6605),(11,6765),(15,6310),(19,6849),(20,132),(21,1791),(22,6323),(26,6515),(29,6054),(33,6434),(34,0),(37,6169),(38,6253),(39,6346),(45,890)] [(3,1907),(4,1695),(8,792),(12,985),(20,1604),(21,893),(28,812),(34,1472),(36,562),(40,1101),(44,646),(45,739),(46,0)] [(3,2595),(9,6670),(10,6729),(11,6889),(15,6433),(19,6973),(20,256),(21,1915),(22,6446),(26,6639),(29,6177),(33,6558),(34,0),(37,6292),(38,6377),(39,6470),(45,1014)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),4166,(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),3263,8453,8512,8672,8460,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),7338,8217,8005,(-1),7531,8756,8544,1827,(-1),(-1)],[(-1),(-1),7102,3698,8230,8018,7641,924,8422,8210,8369,1117,(-1)],[(-1),2583,7439,7498,7961,7749,7308,7914,8341,8129,7500,8453,(-1)],[(-1),7203,7358,7417,7577,8076,8160,8253,8041,8077,8237,8119,(-1)],[(-1),7216,(-1),7108,7167,7661,3210,7782,7706,7866,(-1),8321,1604],[2603,7135,6872,(-1),7192,7327,7411,7795,7773,7857,7950,7987,(-1)],[(-1),6866,7062,7146,7239,7246,7424,7526,7588,6849,7616,7906,(-1)],[(-1),(-1),6981,7065,7158,6323,7155,7161,7641,7725,7818,1101,(-1)],[(-1),(-1),(-1),6731,6815,6908,(-1),7270,7354,7447,0,(-1),(-1)],[(-1),(-1),(-1),(-1),6815,6908,6992,7085,6346,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),1536,(-1),890,(-1),(-1),(-1),(-1),(-1)]]
private def b2_21 : BandAny := BandAny.b3 8 64 (-6) (-4) 18834 7 15 31 [47,23,39] [(3,2300),(4,1340),(8,2501),(12,729),(20,901),(21,2973),(28,2717),(34,901),(36,2556),(40,1176),(44,1551),(45,1486),(46,0)] [(3,2615),(4,4983),(8,0),(12,4372),(20,8119),(21,6616),(34,8119),(36,6600),(40,5220),(44,9304),(45,8325),(46,8119)] [(3,2595),(4,4963),(8,0),(12,4373),(20,8254),(21,4080),(28,6875),(34,8254),(36,6735),(40,5355),(44,9439),(45,8461),(46,8254)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),7283,(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),5116,7484,(-1),(-1),6672,5712,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),(-1),6873,(-1),(-1),10419,9459,(-1),(-1)],[(-1),(-1),(-1),8916,7956,(-1),(-1),10620,(-1),(-1),(-1),8848,(-1)],[(-1),9117,(-1),5332,7700,7345,(-1),(-1),(-1),10419,9459,(-1),(-1)],[(-1),2717,(-1),(-1),8900,7940,11092,10620,7520,6560,(-1),8848,(-1)],[(-1),(-1),9101,(-1),(-1),11604,10836,10419,9459,(-1),5949,(-1),9020],[9333,(-1),(-1),11805,10826,10620,11092,10675,9054,8848,(-1),9295,(-1)],[(-1),9573,(-1),(-1),(-1),8193,10836,(-1),10205,9605,9020,(-1),(-1)],[(-1),9317,12277,11298,11092,7937,(-1),10675,(-1),(-1),(-1),9295,(-1)],[(-1),(-1),12021,11042,10836,(-1),7776,(-1),10205,9605,9020,(-1),(-1)],[(-1),(-1),(-1),11860,10881,10675,(-1),10480,9501,9295,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),10790,9670,9605,(-1),(-1),(-1),(-1),(-1)]]
private def b2_22 : BandAny := BandAny.b3 13 192 0 0 12678 12 25 38 [] [(3,2958),(9,8615),(10,9012),(11,8788),(15,8332),(16,8332),(18,8332),(19,8872),(20,235),(21,2278),(22,8729),(26,8922),(29,8076),(30,8332),(32,8312),(33,8456),(34,0),(37,8199),(38,8660),(39,8369),(45,1377)] [(3,2607),(4,1519),(8,2810),(9,2063),(11,2324),(12,2721),(15,1817),(19,2439),(20,1503),(21,1895),(28,743),(29,1581),(33,2045),(34,1268),(36,2395),(37,1728),(39,1946),(40,2698),(44,0),(45,1088)] [(3,1688),(4,1220),(8,1438),(12,1426),(20,1414),(21,1192),(28,790),(34,1535),(36,1614),(40,1994),(44,468),(45,996),(46,0)] [[(-1),(-1),(-1),(-1),(-1),(-1),(-1),4477,(-1),(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),5768,11222,11619,11395,10307,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),11425,11822,11598,10939,11336,11733,11509,1754,(-1),(-1)],[(-1),(-1),11142,11142,11336,11142,11682,11054,11529,11227,11593,2956,(-1)],[(-1),5088,11539,10907,10683,11053,11732,10985,11063,11246,11643,10375,(-1)],[(-1),10227,10886,11142,10593,11122,11267,11053,11057,11033,11361,10425,(-1)],[(-1),10624,9913,11010,11470,11183,10561,11313,11710,11486,10917,10140,1503],[3021,9971,10727,10727,10477,10727,11267,11030,11099,11030,11570,10190,(-1)],[(-1),8819,11124,10555,10264,10675,11427,10650,9960,10868,11620,9724,(-1)],[(-1),(-1),10471,10727,10241,10707,10851,11030,10705,11010,11154,2698,(-1)],[(-1),(-1),(-1),10594,11055,10764,10145,10897,11358,11067,(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),8199,9287,9748,9457,4075,(-1),(-1),(-1),(-1)],[(-1),(-1),(-1),(-1),(-1),1377,(-1),(-1),(-1),(-1),(-1),(-1),(-1)]]
private def bands2 : List BandAny := [b2_0,b2_1,b2_2,b2_3,b2_4,b2_5,b2_6,b2_7,b2_8,b2_9,b2_10,b2_11,b2_12,b2_13,b2_14,b2_15,b2_16,b2_17,b2_18,b2_19,b2_20,b2_21,b2_22]
private def menus2 : List (List Nat) := [[],[7],[8],[7,9],[10],[7,8,11],[20],[7,9,21],[8,14],[7,10,12],[15],[],[22],[],[8,10,13],[7,9,16,21],[17],[],[18],[],[],[],[19],[],[10],[7,22],[8,14],[],[],[],[],[7,9,16,21],[8,15],[7,17],[10,20],[],[],[7,18],[8,22],[],[],[],[],[],[],[7,19],[],[],[20]]
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s1 : checkS1 pins 4096 160393 rows1 cols1 forbMs domMs bands1 menus1 = true := by rfl
private theorem ok_gap1 : (decide (sumI rows1 + sumI cols1 + sumElem (fun b => b.mX + b.mY) bands1 - 4096 * (4 * (57192 + 1)) ≤ 160393)) = true := by rfl
private theorem ok_dm : checkDomMasks domL domMs = true := by rfl
private theorem ok_domL : domL.length = 49 := rfl
set_option maxRecDepth 200000 in set_option maxHeartbeats 4000000 in
private theorem ok_s2 : checkS2 pins 16 rows2 cols2 domL bands2 menus2 = true := by rfl
private theorem ok_tot2 : (decide (sumI rows2 + sumI cols2 + sumElem BandAny.margin bands2 < 16 * (4 * (57192 + 1)))) = true := by rfl
theorem kill (q : Bij49) (ob : ObeysPins pins q.f)
    (hforb : ∀ i, i < 49 → (nthD forbMs i 0).testBit (q.f i) = false) :
    scoreLHS q.f < 4 * (57192 + 1) :=
  kill_by_S1S2 ok_s1 (of_decide_eq_true ok_gap1) ok_dm ok_domL ok_s2
    (of_decide_eq_true ok_tot2) (by decide) (by decide) q ob hforb
end CertL1


theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h13 hne32 _hne13
  apply Delacorte7Bridge.of_injective_bound g hinj
  intro q hq
  have hne : q.f 32 ≠ 3 := by
    intro heq
    have h1 : q.f 32 = 7 * (g 32).1.val + (g 32).2.val := hq 32
    rw [heq] at h1
    have hlt := (g 32).2.isLt
    exact hne32 (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have ob : Delacorte7.ObeysPins
      [(11,35),(13,27),(17,43),(19,47),(20,5),(21,14),(23,48),(27,2),(29,13),(35,6),(39,1),(41,42),(43,41),(44,7),(47,0)] q.f := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [h11] using hq 11
    · simpa [h13] using hq 13
    · simpa [h17] using hq 17
    · simpa [h19] using hq 19
    · simpa [h20] using hq 20
    · simpa [h21] using hq 21
    · simpa [h23] using hq 23
    · simpa [h27] using hq 27
    · simpa [h29] using hq 29
    · simpa [h35] using hq 35
    · simpa [h39] using hq 39
    · simpa [h41] using hq 41
    · simpa [h43] using hq 43
    · simpa [h44] using hq 44
    · simpa [h47] using hq 47
  have hforb : ∀ i, i < 49 → (Delacorte7.nthD CertL1.forbMs i 0).testBit (q.f i) = false := by
    have hsp : ∀ i, i < 49 → Delacorte7.nthD CertL1.forbMs i 0 = if i == 32 then 8 else 0 := by decide
    have h8 : ∀ s, s < 49 → s ≠ 3 → (8 : Nat).testBit s = false := by decide
    intro i hi
    rw [hsp i hi]
    by_cases h : i = 32
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact h8 (q.f 32) (q.flt 32 (by decide)) hne
    · simp [beq_false_of_ne h]
  exact CertL1.kill q ob hforb
