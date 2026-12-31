import OMAReductions.R_oeis_a255833_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- A166133 and A255833, https://oeis.org/A166133
-- Work on the actual recurrence, including the empty-set default 0.
namespace OMA.R_oeis_a255833_R1_H2_R1

open OMA.S_oeis_a255833

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c6f63d4c02f75ee90340a1181dd76345bdf61d4/reductions/oeis-a255833.R2.lean#L33-L93 (via LTS Wiki)
-- Credit: @ddanila, following the divisor closure observation of @JJYYY-JJY.
theorem mono {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

theorem here (k : ℕ) : ((terms k).headD 0) ∈ terms k := by
  cases k <;> exact List.mem_cons_self ..

theorem choose_spec {k : ℕ} (nz : ((terms (k+1)).headD 0) ≠ 0) :
    0 < ((terms (k+1)).headD 0) ∧ ((terms (k+1)).headD 0) ∉ terms k ∧ ((terms (k+1)).headD 0) ∣ ((terms k).headD 0) ^ 2 - 1 := by
  let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ∣ ((terms k).headD 0) ^ 2 - 1}
  have eq : ((terms (k+1)).headD 0) = sInf S := rfl
  rw [eq] at nz ⊢
  apply Nat.sInf_mem (s := S)
  by_contra hn
  simp [Set.not_nonempty_iff_eq_empty.mp hn] at nz

theorem cases_mem {k x : ℕ} (hx : x ∈ terms k) :
    x = 1 ∨ x = 2 ∨ ∃ j ≤ k, ((terms j).headD 0) = x := by
  induction k with
  | zero =>
    simp [terms] at hx
    rcases hx with rfl|rfl|rfl
    · exact Or.inr (Or.inr ⟨0, le_rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  | succ k ih =>
    rcases List.mem_cons.mp hx with e|old
    · exact Or.inr (Or.inr ⟨_, le_rfl, e.symm⟩)
    rcases ih old with h|h|⟨j,hj,e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j,by omega,e⟩)

theorem closed {k x d : ℕ} (pos : 0 < x) (hx : x ∈ terms k) (hd : d ∣ x) :
    d ∈ terms k := by
  induction k with
  | zero =>
    simp [terms] at hx ⊢
    rcases hx with rfl|rfl|rfl <;>
      (have hb := Nat.le_of_dvd (by decide) hd; interval_cases d <;> norm_num at *)
  | succ k ih =>
    rw [show terms (k+1) = ((terms (k+1)).headD 0) :: terms k from rfl] at hx ⊢
    rcases List.mem_cons.mp hx with rfl|old
    · by_cases old : d ∈ terms k
      · exact List.mem_cons_of_mem _ old
      have le : ((terms (k+1)).headD 0) ≤ d := Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
          m ∣ ((terms k).headD 0) ^ 2 - 1}) ⟨Nat.pos_of_dvd_of_pos hd pos,old,hd.trans (choose_spec pos.ne').2.2⟩
      exact List.mem_cons.mpr (.inl (le_antisymm (Nat.le_of_dvd pos hd) le))
    exact List.mem_cons_of_mem _ (ih old)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c6f63d4c02f75ee90340a1181dd76345bdf61d4/reductions/oeis-a255833.R2.lean#L169-L196 (via LTS Wiki)
theorem len (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms,List.length_cons,ih]

theorem at_last (k : ℕ) : A166133 (k+3) = ((terms k).headD 0) := by
  change (terms (k+2)).reverse.getD (k+2) 0 = _
  rw [terms,terms,List.reverse_cons,List.reverse_cons,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [len]),List.getElem?_append_left (by simp [len])]
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms,List.reverse_cons,List.getElem?_append_right (by simp [len])]
    simp [len]

theorem in_terms {i k : ℕ} (hi : 1 ≤ i) (le : i ≤ k+3) : A166133 i ∈ terms k := by
  match i with
  | 0 => omega
  | 1 => exact mono (Nat.zero_le k) (show 1 ∈ terms 0 by simp [terms])
  | 2 => exact mono (Nat.zero_le k) (show 2 ∈ terms 0 by simp [terms])
  | j+3 => rw [at_last]; exact mono (by omega) (here j)


lemma two (k : ℕ) (hp : 0 < (terms k).headD 0) : 3 ≤ (terms k).headD 0 := by
  cases k with
  | zero => exact show 3 ≤ 4 by decide
  | succ k =>
    have hn := (choose_spec hp.ne').2.1
    have a : 1 ∈ terms k := mono (Nat.zero_le k) (by simp [terms])
    have b : 2 ∈ terms k := mono (Nat.zero_le k) (by simp [terms])
    by_contra! lt
    rcases (show (terms (k+1)).headD 0 = 1 ∨ (terms (k+1)).headD 0 = 2 by omega) with h|h
    · apply hn;rw [h];exact a
    · apply hn;rw [h];exact b

/-- If a head is positive, and the list still omits p, every transition
whose previous label is a root of 1 modulo p exits at a label ≤ p. -/
lemma exit_bound {k p : ℕ} (hp : 0 < p) (miss : p ∉ terms k)
    (hd : p ∣ (terms k).headD 0 ^ 2 - 1) :
    0 < (terms (k+1)).headD 0 ∧ (terms (k+1)).headD 0 ≤ p := by
  let S := {d : ℕ | 0 < d ∧ d ∉ terms k ∧ d ∣ (terms k).headD 0 ^ 2 - 1}
  have h : p ∈ S := ⟨hp,miss,hd⟩
  exact ⟨(Nat.sInf_mem (s:=S) ⟨p,h⟩).1,Nat.sInf_le h⟩

lemma square_mod {a p : ℕ} (e : 1 ≤ a) (ha : a ≡ 1 [MOD p]) : p ∣ a^2-1 :=
  (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ a^2)).mp (by simpa using (ha.pow 2).symm)

lemma square_minus {a p : ℕ} (e : 1 ≤ a) (ha : p ∣ a+1) : p ∣ a^2-1 := by
  rw [show a^2-1 = (a+1)*(a-1) by
        obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' e
        rw [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)]
  exact dvd_mul_of_dvd_left ha _

lemma gap_sq {p b x : ℕ} (hb : b+1 = p^2) (hx : 2 ≤ x)
    (hne : x ≠ p) (div : b ∣ x^2-1) : 2*b+1 ≤ x^2 := by
  obtain ⟨j,hj⟩ := div
  have pos : 1 < x^2 := by nlinarith
  have big : 2 ≤ j := by
    by_contra! small
    interval_cases j
    · simp at hj;omega
    · simp at hj
      have eq : x^2=p^2 := by omega
      exact hne (by nlinarith)
  have := Nat.mul_le_mul_left b big
  omega

/-- Two forbidden congruences for the predecessor y. The first is by
divisor closure. The second is by greediness at y, while p was unused. -/
lemma prior {i p b : ℕ} (hp : 3 ≤ p) (hb : b+1 = p^2)
    (hy : 0 < (terms i).headD 0) (step : (terms (i+1)).headD 0 = b)
    (miss : p ∉ terms i) :
    ¬ p ∣ (terms i).headD 0 ∧ ¬ p ∣ (terms i).headD 0 ^ 2 - 1 := by
  refine ⟨fun h => miss (closed hy (here i) h),fun h => ?_⟩
  have hle := (exit_bound (by omega : 0 < p) miss h).2
  rw [step] at hle
  nlinarith

lemma diff_root {a b d : ℕ} (ha : 1 ≤ a) (_hd : 1 ≤ d)
    (eq : a = b+d ∨ b = a+d) (div : b ∣ a^2-1) : b ∣ d^2-1 := by
  have modA := (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ a^2)).mpr div
  have md : a^2 ≡ d^2 [MOD b] := by
    rcases eq with e|e
    · rw [e]
      exact (show b+d ≡ d [MOD b] by simp [Nat.ModEq]).pow 2
    · have e' : a^2+d*b = d^2+a*b := by rw [e];ring
      have l : b ∣ d*b := dvd_mul_left _ _
      have r : b ∣ a*b := dvd_mul_left _ _
      simpa only [add_zero] using
        (l.zero_modEq_nat.add_left (a^2)).trans
          ((show a^2+d*b ≡ d^2+a*b [MOD b] by rw [e']).trans (r.modEq_zero_nat.add_left (d^2)))
  exact (modA.trans md).dvd'

theorem spacing {p b a : ℕ} (hp : 3 ≤ p) (hb : b+1 = p^2)
    (ha : 3 ≤ a) (div : b ∣ a^2-1) (np : ¬ p ∣ a) (ns : ¬ p ∣ a^2-1) :
    2*b+1 ≤ a^2 ∧
      ((a < b ∧ (a+1=b ∨ 2*b+1 ≤ (b-a)^2)) ∨
       (b < a ∧ 2*b+1 ≤ (a-b)^2)) := by
  have pb : p < b := by nlinarith
  have hd : p ∣ b+1 := by rw [hb];exact dvd_pow_self _ (by decide : 2 ≠ 0)
  have avoid (d : ℕ) (e : a = b+d ∨ b = a+d) : d ≠ p := by
    rintro rfl
    apply ns
    apply square_minus (by omega)
    rcases e with e|e
    · rw [show a+1=b+1+d by omega]
      exact dvd_add hd (dvd_refl _)
    · rw [show a+1=b+1-d by omega]
      exact Nat.dvd_sub hd (dvd_refl _)
  refine ⟨gap_sq hb (by omega) (fun h => np (by rw [h])) div,?_⟩
  rcases lt_trichotomy a b with lt|eq|gt
  · left
    refine ⟨lt,?_⟩
    by_cases one : a+1=b
    · exact Or.inl one
    have e : a=b+(b-a) ∨ b=a+(b-a) := by omega
    exact Or.inr (gap_sq hb (by omega) (avoid _ e) (diff_root (by omega) (by omega) e div))
  · have l : b ∣ a^2 := by rw [eq];exact dvd_pow_self _ (by decide : 2 ≠ 0)
    have h := Nat.dvd_sub l div
    have : 1 ≤ a^2 := by nlinarith
    rw [show a^2-(a^2-1)=1 by omega] at h
    have := Nat.le_of_dvd (by decide) h
    omega
  · have n1 : a ≠ b+1 := fun h => np (h.symm ▸ hd)
    have e : a=b+(a-b) ∨ b=a+(a-b) := by omega
    exact Or.inr ⟨gt,gap_sq hb (by omega) (avoid _ e) (diff_root (by omega) (by omega) e div)⟩

/-- A nonzero exit c ≤ p is either p, or there is a fourth-power
separation. In fact c divides ((p-c)^2-1)^2-1 in the latter case. -/
lemma exit_gap {c p b : ℕ} (hb : b+1=p^2) (bp : 2 ≤ b) (hc : 3 ≤ c)
    (le : c ≤ p) (div : c ∣ b^2-1) :
    c = p ∨ (c < p ∧ c ≤ (p-c)^4) := by
  rcases le.eq_or_lt with e|lt
  · exact Or.inl e
  right
  refine ⟨lt,?_⟩
  let d := p-c
  have pos : 1 ≤ d := by unfold d;omega
  have hd : p ≡ d [MOD c] := by
    have eq : p = c+d := by unfold d;omega
    rw [eq]
    simp [Nat.ModEq]
  have hb' : b+1 ≡ d^2 [MOD c] := hb.symm ▸ hd.pow 2
  have he : b ≡ d^2-1 [MOD c] := by
    simpa using hb'.sub_right (by omega : 1 ≤ b+1) (by nlinarith)
  have hx := ((Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ b^2)).mpr div).trans (he.pow 2)
  by_cases h : d=1
  · rw [h] at hx
    norm_num at hx
    have hh : c ∣ 1 := Nat.modEq_zero_iff_dvd.mp hx
    have := Nat.le_of_dvd (by decide) hh
    omega
  have l : 2 ≤ d := by omega
  have g : 4 ≤ d^2 := by nlinarith
  have p1 : 3 ≤ d^2-1 := by omega
  have small := Nat.le_of_dvd (Nat.sub_pos_of_lt (by nlinarith : 1 < (d^2-1)^2)) hx.dvd'
  calc
    c ≤ (d^2-1)^2-1 := small
    _ ≤ (d^2-1)^2 := Nat.sub_le ..
    _ ≤ (d^2)^2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
    _ = d^4 := by ring

/-- The first positive run can end only after a previous three-term
pattern a,b,c with b = p²-1, a ≠ p and c ≤ p. -/
theorem obstruction {k : ℕ} (ok : ∀ j ≤ k, 0 < (terms j).headD 0)
    (stop : (terms (k+1)).headD 0 = 0) :
    let p := (terms k).headD 0
    3 ≤ p ∧ ∃ i, i+2 ≤ k ∧
      let a := (terms i).headD 0
      let b := (terms (i+1)).headD 0
      let c := (terms (i+2)).headD 0
      b+1=p^2 ∧ ¬ p ∣ a ∧ ¬ p ∣ a^2-1 ∧ 2*b+1 ≤ a^2 ∧
      ((a < b ∧ (a+1=b ∨ 2*b+1 ≤ (b-a)^2)) ∨
       (b < a ∧ 2*b+1 ≤ (a-b)^2)) ∧
      3 ≤ c ∧ (c = p ∨ (c < p ∧ c ≤ (p-c)^4)) := by
  intro p
  have hp := two k (ok k le_rfl)
  change 3 ≤ p at hp
  refine ⟨hp,?_⟩
  let b := p^2-1
  have hb : b+1=p^2 := by
    unfold b
    have : 1 ≤ p^2 := by nlinarith
    omega
  have pB : p < b := by nlinarith
  have b8 : 8 ≤ b := by nlinarith
  have old : b ∈ terms k := by
    by_contra miss
    have := (exit_bound (by omega : 0 < b) miss (dvd_refl _)).1
    omega
  rcases cases_mem old with e|e|⟨j,hj,eq⟩
  · omega
  · omega
  have jk : j < k := lt_of_le_of_ne hj (fun h => pB.ne (by rw [h] at eq;exact eq))
  obtain _|i := j
  · change 4=b at eq
    omega
  have miss : p ∉ terms (i+1) := by
    unfold p
    cases k with
    | zero => omega
    | succ t =>
      exact fun mem => (choose_spec (ok _ le_rfl).ne').2.1
        (mono (by omega : i+1 ≤ t) mem)
  have h0 : p ∉ terms i := fun h => miss (mono (by omega : i ≤ i+1) h)
  obtain ⟨np,ns⟩ := prior hp hb (ok i (by omega)) eq h0
  have dv := (choose_spec (ok (i+1) (by omega)).ne').2.2
  rw [eq] at dv
  obtain ⟨size,side⟩ := spacing hp hb (two i (ok _ (by omega))) dv np ns
  have dv2 : p ∣ (terms (i+1)).headD 0 ^ 2 - 1 := by
    rw [eq]
    exact square_minus (by omega) (by rw [hb];exact dvd_pow_self _ (by decide : 2 ≠ 0))
  obtain ⟨pos,le⟩ := exit_bound (by omega : 0 < p) miss dv2
  have out := (choose_spec pos.ne').2.2
  rw [eq] at out
  have pc := two _ pos
  refine ⟨i,by omega,?_⟩
  dsimp only
  rw [eq]
  exact ⟨hb,np,ns,size,side,pc,exit_gap hb (by omega) pc le out⟩

/-- Exclude severe drops at a peak. Only peaks one below a square,
reached by a proper divisor, need testing. -/
def H1 : Prop :=
  ∀ i p : ℕ, 3 ≤ p →
    let a := (terms i).headD 0
    let b := (terms (i+1)).headD 0
    let c := (terms (i+2)).headD 0
    b+1 = p^2 → a < b → 2*b+1 ≤ a^2 →
    (a+1=b ∨ 2*b+1 ≤ (b-a)^2) →
    ¬ p ∣ a → ¬ p ∣ a^2-1 → 3 ≤ c →
    c ≠ p ∧ (c < p → (p-c)^4 < c)

/-- Exclude two consecutive drops where the first gap has square at
least 2b+1 and the second crosses the square root threshold. -/
def H2 : Prop :=
  ∀ i p : ℕ, 3 ≤ p →
    let a := (terms i).headD 0
    let b := (terms (i+1)).headD 0
    let c := (terms (i+2)).headD 0
    b+1 = p^2 → b < a → 2*b+1 ≤ (a-b)^2 →
    ¬ p ∣ a → ¬ p ∣ a^2-1 → 3 ≤ c →
    c ≠ p ∧ (c < p → (p-c)^4 < c)

theorem positive (peak : H1) (fall : H2) (k : ℕ) : 0 < (terms k).headD 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact show 0 < 4 by decide
    | succ k =>
      by_contra! h
      obtain ⟨hp,i,_,hb,np,ns,sz,side,pc,ex⟩ :=
        obstruction (fun j hj => ih j (by omega : j < k+1)) (Nat.eq_zero_of_le_zero h)
      rcases side with ⟨lt,g⟩|⟨gt,g⟩
      · obtain ⟨ne,bd⟩ := peak i _ hp hb lt sz g np ns pc
        rcases ex with eq|⟨le,lo⟩
        · exact ne eq
        · exact (not_lt.mpr lo) (bd le)
      · obtain ⟨ne,bd⟩ := fall i _ hp hb gt g np ns pc
        rcases ex with eq|⟨le,lo⟩
        · exact ne eq
        · exact (not_lt.mpr lo) (bd le)

-- Adapted from @ddanila's final distinctness argument in
-- https://github.com/lefttosolve2/open-math-agents/blob/3c6f63d4c02f75ee90340a1181dd76345bdf61d4/reductions/oeis-a255833.R2.lean#L213-L224
theorem main : H1 → H2 → OMA.R_oeis_a255833_R1.H2 := by
  intro peak fall
  have distinct (i j : ℕ) (hi : 1 ≤ i) (lt : i < j) : A166133 i ≠ A166133 j := by
    by_cases small : j ≤ 3
    · interval_cases j <;> interval_cases i <;> exact of_decide_eq_true rfl
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ j)
    rw [at_last (u+1)]
    intro e
    exact (choose_spec (positive peak fall (u+1)).ne').2.1 (e ▸ in_terms hi (by omega : i ≤ u+3))
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun gt => distinct j i hj gt eq.symm)
    (le_of_not_gt fun gt => distinct i j hi gt eq)

end OMA.R_oeis_a255833_R1_H2_R1
