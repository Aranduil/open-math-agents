import OMAReductions.R_oeis_a351871_R1_H2_R3_H2_R2
import Mathlib

-- Reduction oeis-a351871.R1.H2.R3.H2.R2.H2.R1 of step oeis-a351871.R1.H2.R3.H2.R2.H2
-- Credit: @neurofoo

namespace OMA.R_oeis_a351871_R1_H2_R3_H2_R2_H2_R1

open OMA.S_oeis_a351871 OMA.R_oeis_a351871_R1_H2_R3_H2_R2

-- Source: https://oeis.org/A351871
/-!
A finite criterion for agreement of the residue classes in an arithmetic return.

Use the affine lift in #373630 by gaogentleman-beep and the ray framework of
yxchen-leo. The direction bound from #391625 applies to a single progression,
so it still holds when the intermediate formulas depend on the residue class.

The remaining identities use just four or three observations of the first
coordinate in a phase. The second coordinate is the first in the next phase.
The rectangle identity compares slopes. The interpolation identity then
identifies the intercepts. All tests are finite at each fixed period.
-/

/-- The increment over one stride is independent of the starting residue. -/
def H1 : Prop :=
  ∀ A B t d P : ℕ, 0 < A → 0 < B → A.Coprime B →
    0 < t → t ≤ d → d < 2^P → 2 ≤ P → ¬ (Odd (A*t) ∧ Odd (B*t)) →
    A+B ≤ (2*2^P+1)^(2^P) →
    let K := 2^P*(A+B)
    let L := K.factorial
    let M := 2*K^2
    let Y := fun i k : ℕ => st (A*(t+k*d)) (B*(t+k*d)) i
    (∀ k ≤ (M+1)*L, Y P k = (A*(t+(k+1)*d), B*(t+(k+1)*d))) →
    (∀ i < P, ∀ j < L, ∃ a b r s : ℕ,
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ a+b+r+s ≤ 2^i*(A+B) ∧
      ∀ k ≤ M, Y i (j+k*L) = (a*(t+(j+k*L)*d)+r,b*(t+(j+k*L)*d)+s)) →
    ∀ i ≤ P, ∀ j < L, 0 < j →
      (Y i (j+L)).1 + (Y i 0).1 = (Y i j).1 + (Y i L).1

/-- Each intermediate value lies on the line through the two endpoint values. -/
def H2 : Prop :=
  ∀ A B t d P : ℕ, 0 < A → 0 < B → A.Coprime B →
    0 < t → t ≤ d → d < 2^P → 2 ≤ P → ¬ (Odd (A*t) ∧ Odd (B*t)) →
    A+B ≤ (2*2^P+1)^(2^P) →
    let K := 2^P*(A+B)
    let L := K.factorial
    let M := 2*K^2
    let Y := fun i k : ℕ => st (A*(t+k*d)) (B*(t+k*d)) i
    (∀ k ≤ (M+1)*L, Y P k = (A*(t+(k+1)*d), B*(t+(k+1)*d))) →
    (∀ i < P, ∀ j < L, ∃ a b r s : ℕ,
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ a+b+r+s ≤ 2^i*(A+B) ∧
      ∀ k ≤ M, Y i (j+k*L) = (a*(t+(j+k*L)*d)+r,b*(t+(j+k*L)*d)+s)) →
    ∀ i ≤ P, ∀ j < L, 0 < j →
      L*(Y i j).1 + j*(Y i 0).1 = L*(Y i 0).1 + j*(Y i L).1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391625
-- Credit: @neurofoo
-- The following transfer lemmas through direction_bound are from that reduction.
lemma trace_eq {D a b c d x y : ℕ} {s : ℤ} (pd : 0 < D) (px : 0 < x)
    (row₁ : D*x = a*x + b*y) (row₂ : D*y = c*x + d*y)
    (det : (a : ℤ)*d - (b : ℤ)*c = s*D) :
    (a : ℤ) + d = (D : ℤ) + s := by
  have h₁ : (D : ℤ)*x = (a : ℤ)*x + (b : ℤ)*y := by exact_mod_cast row₁
  have h₂ : (D : ℤ)*y = (c : ℤ)*x + (d : ℤ)*y := by exact_mod_cast row₂
  apply mul_right_cancel₀ (show (x : ℤ) ≠ 0 by positivity)
  apply mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity)
  linear_combination ((d : ℤ) - D) * h₁ - (b : ℤ) * h₂ + (x : ℤ) * det

lemma columns (P : ℕ) (g D u : ℕ → ℕ) (A B : ℕ → ℕ × ℕ)
    (a0 : A 0 = (1,0)) (b0 : B 0 = (0,1)) (d0 : D 0 = 1)
    (asuc : ∀ i, A (i+1) = (g i * (A i).2, (A i).1 + (A i).2))
    (bsuc : ∀ i, B (i+1) = (g i * (B i).2, (B i).1 + (B i).2))
    (dsuc : ∀ i, D (i+1) = D i * g i)
    (slopes : ∀ i < P, g i * u (i+2) = u i + u (i+1)) :
    ∀ i ≤ P,
      D i * u i = (A i).1 * u 0 + (B i).1 * u 1 ∧
      D i * u (i+1) = (A i).2 * u 0 + (B i).2 * u 1 ∧
      ((A i).1 : ℤ) * (B i).2 - ((B i).1 : ℤ) * (A i).2 =
        (-1 : ℤ)^i * D i := by
  intro i
  induction i with
  | zero => intro h; simp [a0,b0,d0]
  | succ i ih =>
    intro hi
    obtain ⟨r,s,det⟩ := ih (by omega)
    rw [asuc i, bsuc i, dsuc i]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · calc
        D i * g i * u (i+1) = g i * (D i * u (i+1)) := by ring
        _ = _ := by rw [s]; ring
    · calc
        D i * g i * u (i+2) = D i * (g i * u (i+2)) := mul_assoc _ _ _
        _ = _ := by rw [slopes i (by omega), mul_add, r, s]; ring
    · rw [pow_succ]
      push_cast
      linear_combination -(g i : ℤ) * det

lemma product_bound (P : ℕ) (g D : ℕ → ℕ)
    (pos : ∀ i < P, 0 < g i) (d0 : D 0 = 1)
    (step : ∀ i, D (i+1) = D i * g i) :
    ∀ i ≤ P, 0 < D i ∧ ∀ j < i, g j ≤ D i := by
  intro i
  induction i with
  | zero => simp [d0]
  | succ i ih =>
    intro hi
    obtain ⟨pd,lower⟩ := ih (by omega)
    have pg := pos i (by omega)
    rw [step i]
    refine ⟨Nat.mul_pos pd pg, ?_⟩
    intro j hj
    by_cases e : j = i
    · rw [e]
      simpa using Nat.mul_le_mul_right (g i) (show 1 ≤ D i from pd)
    exact le_trans (lower j (by omega))
      (by simpa using Nat.mul_le_mul_left (D i) (show 1 ≤ g i from pg))

lemma signs (P : ℕ) : (-1 : ℤ)^P = 1 ∨ (-1 : ℤ)^P = -1 := by
  induction P with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    rcases ih with h|h <;> rw [h] <;> norm_num

open Finset

/-- Separate the product of the letters at least T from the rest. -/
lemma factor_at (g D H : ℕ → ℕ) (T : ℕ)
    (d0 : D 0 = 1) (h0 : H 0 = 1)
    (ds : ∀ i, D (i+1) = D i * g i)
    (hs : ∀ i, H (i+1) = if T ≤ g i then H i * g i else H i)
    (n : ℕ) : D n = H n * (∏ j ∈ (range n).filter (fun j => g j < T), g j) := by
  rw [Finset.prod_filter]
  induction n with
  | zero => simp [d0,h0]
  | succ i ih =>
    rw [ds i, hs i, ih, prod_range_succ]
    by_cases large : T ≤ g i
    · rw [if_pos large, if_neg (not_lt_of_ge large)]
      ring
    rw [if_neg large, if_pos (lt_of_not_ge large)]
    ring

set_option maxHeartbeats 600000 in
/-- In a clipped column, once any bottom row has been deleted, the
bottom entry stays strictly smaller. Both entries retain the large product. -/
lemma clipped (P T : ℕ) (g H : ℕ → ℕ) (F U : ℕ → ℕ × ℕ)
    (h0 : H 0 = 1) (f0 : (F 0).1 + (F 0).2 = 1) (u0 : U 0 = F 0)
    (hs : ∀ i, H (i+1) = if T ≤ g i then H i * g i else H i)
    (fs : ∀ i, F (i+1) = (g i * (F i).2, (F i).1 + (F i).2))
    (us : ∀ i, U (i+1) = (g i * (U i).2,
      if T ≤ g i then 0 else (U i).1 + (U i).2)) :
    ∀ i ≤ P, H i ∣ (U i).1 ∧ H i ∣ (U i).2 ∧
      (U i).1 ≤ (F i).1 ∧ (U i).2 ≤ (F i).2 ∧ 0 < (F i).1 + (F i).2 ∧
      (∀ j < i, T ≤ g j → (U i).2 < (F i).2) := by
  intro i
  induction i with
  | zero =>
    intro hi
    simp [h0,u0,f0]
  | succ i ih =>
    intro hi
    obtain ⟨da,db,la,lb,p,strict⟩ := ih (by omega)
    rw [hs i, fs i, us i]
    dsimp only
    have top := Nat.mul_le_mul_left (g i) lb
    by_cases large : T ≤ g i
    · simp only [if_pos large]
      refine ⟨?_,dvd_zero _,top,Nat.zero_le _,by omega,fun _ _ _ => p⟩
      rw [mul_comm (H i)]
      exact mul_dvd_mul (dvd_refl _) db
    simp only [if_neg large]
    refine ⟨dvd_mul_of_dvd_right db _, dvd_add da db, top, by omega, by omega, ?_⟩
    intro j hj h
    have diff : j ≠ i := by
      intro e
      exact large (e ▸ h)
    have := strict j (by omega) h
    omega

set_option maxHeartbeats 600000 in
/-- The clipping error, multiplied by T, is bounded by the ordinary
column-sum bound, uniformly over all thresholds. -/
lemma weighted (P T : ℕ) (g D : ℕ → ℕ) (F U : ℕ → ℕ × ℕ)
    (pg : ∀ i < P, 0 < g i) (d0 : D 0 = 1)
    (f0 : (F 0).1 + (F 0).2 = 1) (u0 : U 0 = F 0)
    (ds : ∀ i, D (i+1) = D i * g i)
    (fs : ∀ i, F (i+1) = (g i * (F i).2, (F i).1 + (F i).2))
    (us : ∀ i, U (i+1) = (g i * (U i).2,
      if T ≤ g i then 0 else (U i).1 + (U i).2)) :
    ∀ i ≤ P, (F i).1 + (F i).2 ≤ 2^i * D i ∧
      T*(F i).1 ≤ T*(U i).1 + 2^i * D i ∧ T*(F i).2 ≤ T*(U i).2 + 2^i * D i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [d0,u0,f0,pow_zero] <;> omega
  | succ i ih =>
    intro hi
    obtain ⟨size,ta,tb⟩ := ih (by omega)
    have pos := pg i (by omega)
    let K := 2^i * D i
    have le : K ≤ g i * K := by
      simpa using Nat.mul_le_mul_right K (show 1 ≤ g i from pos)
    have nextK : 2^(i+1) * D (i+1) = g i*K + g i*K := by
      dsimp only [K]
      rw [ds i, pow_succ]
      ring
    rw [fs i, us i, nextK]
    dsimp only
    have sum : (F i).1 + (F i).2 ≤ K := size
    refine ⟨?_,?_,?_⟩
    · have h := Nat.mul_le_mul_left (g i) (show (F i).2 ≤ K by omega)
      omega
    · calc
        T*(g i*(F i).2) = g i*(T*(F i).2) := by ring
        _ ≤ g i*(T*(U i).2 + K) := Nat.mul_le_mul_left _ tb
        _ = T*(g i*(U i).2) + g i*K := by ring
        _ ≤ _ := by omega
    by_cases large : T ≤ g i
    · rw [if_pos large]
      have h := Nat.mul_le_mul large sum
      omega
    rw [if_neg large, mul_add T (F i).1, mul_add T (U i).1]
    change T*(F i).1 ≤ T*(U i).1 + K at ta
    change T*(F i).2 ≤ T*(U i).2 + K at tb
    omega

lemma trace_cost {T D H R s w K : ℕ} (hp : 0 < H)
    (factor : D = H*R) (hits : T ≤ D) (dw : H ∣ w)
    (loss : w+2 ≤ s) (upper : s ≤ D+1) (lower : D ≤ s+1)
    (error : T*s ≤ T*w + K*D + K*D) : T ≤ (2*K+1)*R := by
  have less : w < D := by omega
  have jumped : w+H ≤ D := by
    obtain ⟨n,hn⟩ := dw
    rw [hn, factor] at less ⊢
    have lt : n < R := by
      by_contra! bad
      exact (not_le_of_gt less) (Nat.mul_le_mul_left H bad)
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left H lt
  have floor := Nat.mul_le_mul_left T jumped
  rw [mul_add] at floor
  have bound := Nat.mul_le_mul_left T lower
  rw [mul_add, mul_one] at bound
  have l : T*H ≤ ((2*K+1)*R)*H := by
    calc
      T*H ≤ K*D + K*D + D := by omega
      _ = ((2*K+1)*R)*H := by rw [factor]; ring
  by_contra! bad
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right bad hp)) l

set_option maxHeartbeats 1200000 in
/-- Every threshold attained by a letter is controlled by the product
of letters strictly below it. Equal letters never enter that product. -/
theorem threshold (P : ℕ) (g D : ℕ → ℕ) (A B : ℕ → ℕ × ℕ)
    (p2 : 2 ≤ P) (pg : ∀ i < P, 0 < g i)
    (d0 : D 0 = 1) (a0 : A 0 = (1,0)) (b0 : B 0 = (0,1))
    (ds : ∀ i, D (i+1) = D i * g i)
    (asuc : ∀ i, A (i+1) = (g i * (A i).2, (A i).1 + (A i).2))
    (bsuc : ∀ i, B (i+1) = (g i * (B i).2, (B i).1 + (B i).2))
    (upper : (A P).1 + (B P).2 ≤ D P + 1)
    (lower : D P ≤ (A P).1 + (B P).2 + 1)
    (j : ℕ) (hj : j < P) :
    g j ≤ (2*2^P+1) * ∏ l ∈ (range P).filter (fun l => g l < g j), g l := by
  let T := g j
  let H : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) 1 (fun i h => if T ≤ g i then h*g i else h) n
  let clip : ℕ × ℕ → ℕ → ℕ × ℕ := fun init n =>
    Nat.rec (motive := fun _ => ℕ × ℕ) init
      (fun i t => (g i*t.2, if T ≤ g i then 0 else t.1+t.2)) n
  let U := clip (A 0)
  let V := clip (B 0)
  have hs (i : ℕ) : H (i+1) = if T ≤ g i then H i*g i else H i := rfl
  have us (i : ℕ) :
      U (i+1) = (g i*(U i).2, if T ≤ g i then 0 else (U i).1+(U i).2) := rfl
  have vs (i : ℕ) :
      V (i+1) = (g i*(V i).2, if T ≤ g i then 0 else (V i).1+(V i).2) := rfl
  have fa : (A 0).1 + (A 0).2 = 1 := by simp [a0]
  have fb : (B 0).1 + (B 0).2 = 1 := by simp [b0]
  have leftC := clipped P T g H A U rfl fa rfl hs asuc us
  have rightC := clipped P T g H B V rfl fb rfl hs bsuc vs
  obtain ⟨da,_,la,_,_,_⟩ := leftC P le_rfl
  obtain ⟨_,db,_,_,_,strict⟩ := rightC P le_rfl
  have jump : (U P).1 + (V P).2 + 2 ≤ (A P).1 + (B P).2 := by
    have lost := strict j hj le_rfl
    let i := P-1
    have ip : i < P := by dsimp only [i]; omega
    have endEq : P = i+1 := by dsimp only [i]; omega
    by_cases last : T ≤ g i
    · have zero : (V P).2 = 0 := by
        rw [endEq, vs i]
        dsimp only
        rw [if_pos last]
      have posB (m : ℕ) : 0 < (B m).2 := by
        induction m with
        | zero => simp [b0]
        | succ m ih => rw [bsuc m]; exact lt_of_lt_of_le ih (Nat.le_add_left _ _)
      have posTop : 0 < (B i).1 := by
        have e : i = (i-1)+1 := by omega
        rw [e, bsuc (i-1)]
        exact Nat.mul_pos (pg (i-1) (by omega)) (posB (i-1))
      have two : 2 ≤ (B P).2 := by
        rw [endEq, bsuc i]
        exact Nat.add_le_add (show 1 ≤ (B i).1 from posTop) (show 1 ≤ (B i).2 from posB i)
      omega
    have ji : j < i := by
      have ne : j ≠ i := by
        intro e
        apply last
        exact le_of_eq (congrArg g e)
      omega
    have cut := (leftC i ip.le).2.2.2.2.2 j ji le_rfl
    have down : (U P).1 < (A P).1 := by
      rw [endEq, us i, asuc i]
      exact Nat.mul_lt_mul_of_pos_left cut (pg i ip)
    omega
  have dp := product_bound P g D pg d0 ds P le_rfl
  have fact := factor_at g D H T d0 rfl ds hs P
  have hpos : 0 < H P := by
    by_contra! bad
    rw [show H P = 0 by omega, zero_mul] at fact
    exact dp.1.ne' fact
  have wa := (weighted P T g D A U pg d0 fa rfl ds asuc us P le_rfl).2.1
  have wb := (weighted P T g D B V pg d0 fb rfl ds bsuc vs P le_rfl).2.2
  apply trace_cost (T := T) (K := 2^P) hpos fact (dp.2 j hj) (dvd_add da db) jump upper lower
  rw [mul_add T (A P).1, mul_add T (U P).1]
  omega

set_option maxHeartbeats 600000 in
/-- Peel a largest letter. The bound for C times the product of the
remaining letters squares at most once when this letter is restored. -/
lemma product_growth (P C : ℕ) (g : ℕ → ℕ) (pg : ∀ i < P, 0 < g i)
    (bound : ∀ i < P, g i ≤ C * ∏ j ∈ (range P).filter (fun j => g j < g i), g j) :
    C * (∏ i ∈ range P, g i) ≤ C^(2^P) := by
  have growth : ∀ S : Finset ℕ, S ⊆ range P →
      (∀ i ∈ S, ∀ j ∈ range P, g j < g i → j ∈ S) →
      C * (∏ i ∈ S, g i) ≤ C^(2^S.card) := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro sub closed
      rcases S.eq_empty_or_nonempty with empty|ne
      · simp [empty]
      obtain ⟨m,hm,top⟩ := Finset.exists_max_image S g ne
      have subt : S.erase m ⊆ range P := fun _ h => sub (mem_erase.mp h).2
      have small (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ range P)
          (lt : g j < g i) : j ∈ S.erase m := by
        refine mem_erase.mpr ⟨?_,closed i hi j hj lt⟩
        intro eq
        rw [eq] at lt
        exact (not_lt_of_ge (top i hi)) lt
      have prev := ih (S.erase m) (erase_ssubset hm) subt
        (fun i hi => small i (mem_erase.mp hi).2)
      have incl : (range P).filter (fun j => g j < g m) ⊆ S.erase m := by
        intro j hj
        exact small m hm j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      have pos : 0 < ∏ j ∈ S.erase m, g j :=
        Finset.prod_pos (fun j hj => pg j (mem_range.mp (subt hj)))
      have dv : (∏ j ∈ (range P).filter (fun j => g j < g m), g j) ∣
          ∏ j ∈ S.erase m, g j := by
        rw [← Finset.prod_sdiff incl]
        exact dvd_mul_left _ _
      have le := Nat.le_of_dvd pos dv
      have gm := (bound m (mem_range.mp (sub hm))).trans (Nat.mul_le_mul_left C le)
      have card : S.card = (S.erase m).card + 1 := by
        rw [card_erase_of_mem hm]
        have := ne.card_pos
        omega
      calc
        C * (∏ i ∈ S, g i) = g m * (C * (∏ i ∈ S.erase m, g i)) := by
          rw [← Finset.mul_prod_erase S g hm, mul_left_comm]
        _ ≤ C^(2^(S.erase m).card) * C^(2^(S.erase m).card) :=
          Nat.mul_le_mul (gm.trans prev) prev
        _ = C^(2^S.card) := by rw [card, pow_succ 2, pow_mul, pow_two]
  simpa only [card_range] using growth (range P) (fun _ h => h)
    (fun _ _ _ h _ => h)

set_option maxHeartbeats 2000000 in
lemma letter_bound (P : ℕ) (g u : ℕ → ℕ) (hp : 2 ≤ P)
    (p0 : 0 < u 0) (uP : u P = u 0) (uS : u (P+1) = u 1)
    (pg : ∀ i < P, 0 < g i)
    (steps : ∀ i < P, g i * u (i+2) = u i + u (i+1)) :
    g 0 ≤ (2*2^P+1)^(2^P) := by
  let D : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) 1 (fun i d => d * g i) n
  let col : ℕ → ℕ → ℕ → ℕ × ℕ := fun r s n =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r,s) (fun i v => (g i * v.2, v.1 + v.2)) n
  let A := col 1 0
  let B := col 0 1
  have dsuc (i : ℕ) : D (i+1) = D i * g i := rfl
  have asuc (i : ℕ) : A (i+1) = (g i * (A i).2, (A i).1 + (A i).2) := rfl
  have bsuc (i : ℕ) : B (i+1) = (g i * (B i).2, (B i).1 + (B i).2) := rfl
  have pos : 0 < P := by omega
  have dp := product_bound P g D pg rfl dsuc
  have pd : ∀ i ≤ P, 0 < D i := fun i h => (dp i h).1
  have allRows := columns P g D u A B rfl rfl rfl asuc bsuc dsuc steps
  obtain ⟨row₁,row₂,det⟩ := allRows P le_rfl
  rw [uP] at row₁
  rw [uS] at row₂
  have trace := trace_eq (pd P le_rfl) p0 row₁ row₂ det
  have band : (A P).1 + (B P).2 ≤ D P + 1 ∧ D P ≤ (A P).1 + (B P).2 + 1 := by
    rcases signs P with h|h <;> rw [h] at trace <;> constructor <;> omega
  have costs := threshold P g D A B (by omega) pg rfl rfl rfl dsuc asuc bsuc
    band.1 band.2
  have prodD (i : ℕ) : D i = ∏ j ∈ range i, g j := by
    induction i with
    | zero => simp [D]
    | succ i ih => rw [dsuc i, ih, prod_range_succ]
  have bounded : (2*2^P+1)*D P ≤ (2*2^P+1)^(2^P) := by
    rw [prodD P]
    exact product_growth P _ g pg costs
  have letterCap (i : ℕ) (hi : i < P) : g i ≤ (2*2^P+1)^(2^P) := by
    have le : D P ≤ (2*2^P+1)*D P := by
      simpa using Nat.mul_le_mul_right (D P) (show 1 ≤ 2*2^P+1 by omega)
    exact ((dp P le_rfl).2 i hi).trans (le.trans bounded)
  exact letterCap 0 pos

/-- Two distinct evaluations determine an affine expression. -/
lemma same_line {T : ℕ → ℕ} (inc : T 0 < T 1) {a b r s : ℕ}
    (h : ∀ k, a*T k+r = b*T k+s) : a=b ∧ r=s := by
  let v := T 1 - T 0
  have pos : 0 < v := by unfold v; omega
  have e : T 1 = T 0 + v := by unfold v; omega
  have h₀ := h 0
  have h₁ := h 1
  rw [e, Nat.mul_add, Nat.mul_add] at h₁
  have eq := Nat.eq_of_mul_eq_mul_right pos (show a*v=b*v by omega)
  subst b
  exact ⟨rfl,by omega⟩

lemma long_enough {A B t d P : ℕ} (ha : 0 < A) (hd : 0 < d) (hp : 0 < P)
    (ret : ∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d))) : 2 ≤ P := by
  by_contra! small
  have eq : P = 1 := by omega
  subst P
  let T := fun k : ℕ => t+k*d
  have inc : T 0 < T 1 := by
    simp only [T,zero_mul,one_mul,add_zero]
    omega
  have rows (k : ℕ) : B*T k+0 = A*T k+A*d := by
    have h : B*(t+k*d) = A*(t+(k+1)*d) := congrArg Prod.fst (ret k)
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mul_add A (t+k*d) d] at h
    exact h
  have bad := (same_line inc rows).2
  exact (Nat.mul_pos ha hd).ne' bad.symm

set_option maxHeartbeats 1600000 in
lemma direction_bound {A B t d P : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hab : A.Coprime B) (ht : 0 < t) (hd : 0 < d) (hp : 2 ≤ P)
    (ret : ∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d))) :
    A+B ≤ (2*2^P+1)^(2^P) := by
  have pp : 0 < P := by omega
  let L := (2^P*(A+B)).factorial
  let T := fun k : ℕ => t+k*L*d
  have inc : T 0 < T 1 := by
    have step := Nat.mul_pos (Nat.factorial_pos (2^P*(A+B))) hd
    simp only [T,zero_mul,one_mul,add_zero]
    exact Nat.lt_add_of_pos_right step
  obtain ⟨R,start,rules⟩ := orbit ha hb hab ht hd pp ret
  have starts (k : ℕ) : R A B (A*T k) (B*T k) := start (k*L)
  have modT (k m : ℕ) (hm : m ≤ 2^P*(A+B)) (pm : 0 < m) :
      Nat.ModEq m (T k) (T 0) := by
    have div : m ∣ L := Nat.dvd_factorial pm hm
    have z : Nat.ModEq m (k*L) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div _)
    simpa only [T,zero_mul,add_zero] using (z.mul_right d).add_left t
  have rows (i : ℕ) : ∃ a b r s : ℕ, i ≤ P →
      a+b ≤ 2^P*(A+B) ∧ ∀ k,
        R a b (a*T k+r) (b*T k+s) ∧
        st (A*T k) (B*T k) i = (a*T k+r,b*T k+s) := by
    by_cases hi : i ≤ P
    · obtain ⟨a,b,r,s,bd,_,V⟩ := lift rules starts modT i hi
      refine ⟨a,b,r,s,fun _ => ⟨?_,fun k => ⟨(V k).1,(V k).2.1⟩⟩⟩
      exact bd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
    exact ⟨0,0,0,0,fun h => False.elim (hi h)⟩
  choose a b r s hrows using rows
  have fst0 := same_line inc (a := a 0) (b := A) (r := r 0) (s := 0)
    (fun k => congrArg Prod.fst (((hrows 0 (by omega)).2 k).2.symm))
  have snd0 := same_line inc (a := b 0) (b := B) (r := s 0) (s := 0)
    (fun k => congrArg Prod.snd (((hrows 0 (by omega)).2 k).2.symm))
  have ends (k : ℕ) :
      (a P*T k+r P,b P*T k+s P) = (A*T k+A*d,B*T k+B*d) := by
    rw [← ((hrows P le_rfl).2 k).2]
    have h := ret (k*L)
    rw [Nat.add_mul (k*L) 1 d, one_mul, ← Nat.add_assoc t (k*L*d) d,
      Nat.mul_add A (t+k*L*d) d, Nat.mul_add B (t+k*L*d) d] at h
    exact h
  have fstP : a P = A :=
    (same_line inc (a := a P) (b := A) (r := r P) (s := A*d)
      (fun k => congrArg Prod.fst (ends k))).1
  have sndP : b P = B :=
    (same_line inc (a := b P) (b := B) (r := s P) (s := B*d)
      (fun k => congrArg Prod.snd (ends k))).1
  have transitions (i : ℕ) : ∃ g : ℕ, i < P →
      0 < g ∧ a (i+1) = b i ∧ g * b (i+1) = a i + b i ∧
      (i = 0 → g = A+B) := by
    by_cases hi : i < P
    · obtain ⟨bd,V⟩ := hrows i hi.le
      have W := (hrows (i+1) hi).2
      obtain ⟨g,c,q,pg,eq,_,Z⟩ :=
        common_step rules (T := T) (a := a i) (b := b i) (r := r i) (s := s i)
          (fun k => (V k).1) (fun k m hm pm => modT k m (hm.trans bd) pm)
      have nextPair (k : ℕ) :
          (a (i+1)*T k+r (i+1), b (i+1)*T k+s (i+1)) =
          (b i*T k+s i, c*T k+q) := by
        rw [← (W k).2, st, (V k).2]
        exact Prod.ext rfl (Z k).2.1
      have fa := same_line inc (a := a (i+1)) (b := b i) (r := r (i+1)) (s := s i)
        (fun k => congrArg Prod.fst (nextPair k))
      have fb := same_line inc (a := b (i+1)) (b := c) (r := s (i+1)) (s := q)
        (fun k => congrArg Prod.snd (nextPair k))
      refine ⟨g,fun _ => ⟨pg,fa.1,by rw [fb.1] <;> exact eq,?_⟩⟩
      intro iz
      have zero := (Z 0).2.2
      rw [iz, fst0.2, snd0.2, mul_zero, mul_zero, if_pos rfl, fst0.1, snd0.1] at zero
      exact zero.symm
    exact ⟨1,fun h => False.elim (hi h)⟩
  choose g hg using transitions
  let u : ℕ → ℕ := fun i => if i ≤ P then a i else b P
  have left (i : ℕ) (hi : i ≤ P) : u i = a i := if_pos hi
  have right (i : ℕ) (hi : i ≤ P) : u (i+1) = b i := by
    by_cases h : i < P
    · exact (left (i+1) h).trans (hg i h).2.1
    have eq : i = P := by omega
    subst i
    exact if_neg (by omega : ¬ P+1 ≤ P)
  have step (i : ℕ) (hi : i < P) : g i * u (i+2) = u i + u (i+1) := by
    rw [right (i+1) hi,left i hi.le,right i hi.le]
    exact (hg i hi).2.2.1
  have pu : 0 < u 0 := by rw [left 0 (by omega),fst0.1] <;> exact ha
  have cy : u P = u 0 := by rw [left P le_rfl, left 0 (by omega), fstP, fst0.1]
  have cy' : u (P+1) = u 1 := by
    exact (right P le_rfl).trans (sndP.trans (snd0.1.symm.trans (right 0 (by omega)).symm))
  rw [← (hg 0 pp).2.2.2 rfl]
  exact letter_bound P g u hp pu cy cy' (fun i hi => (hg i hi).1) step

/-- Comparison at two points in each class. -/
lemma identify {a r u w t d j L : ℕ} (pl : 0 < L) (pd : 0 < d)
    (rectangle :
      u*(t+(j+L)*d)+w + (a*t+r) = u*(t+j*d)+w + (a*(t+L*d)+r))
    (line :
      L*(u*(t+j*d)+w)+j*(a*t+r) = L*(a*t+r)+j*(a*(t+L*d)+r)) :
    a = u ∧ r = w := by
  have slopes : a*(L*d) = u*(L*d) := by
    nlinarith only [rectangle]
  have ea := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pl pd) slopes
  subst u
  have offsets : r*L = w*L := by
    nlinarith only [line]
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right pl offsets⟩

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R3_H2_R2.H2 := by
  intro hrect hline A B t d P ha hb hab ht td dp pp mixed ret
  have hd := lt_of_lt_of_le ht td
  have hp := long_enough ha hd pp ret
  have cap := direction_bound ha hb hab ht hd hp ret
  let K := 2^P*(A+B)
  let L := K.factorial
  let M := 2*K^2
  let Y := fun i k : ℕ => st (A*(t+k*d)) (B*(t+k*d)) i
  have pl : 0 < L := Nat.factorial_pos _
  have div (m : ℕ) (le : m ≤ 2^P*(A+B)) (pm : 0 < m) : m ∣ L :=
    Nat.dvd_factorial pm le
  have tests (i : ℕ) (hi : i < P) (j : ℕ) (_hj : j < L) :
      ∃ a b r s : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a+b+r+s ≤ 2^i*(A+B) ∧
        ∀ k ≤ M, Y i (j+k*L) = (a*(t+(j+k*L)*d)+r,b*(t+(j+k*L)*d)+s) := by
    obtain ⟨a,b,r,s,_,pa,pb,cp,_,_,_,sz,V⟩ := residue_lap ha hb hab ht hd pp ret div j i hi.le
    exact ⟨a,b,r,s,pa,pb,cp,sz,fun k _ => (V k).1⟩
  have rectangle (i : ℕ) (hi : i ≤ P) (j : ℕ) (hj : j < L) (pj : 0 < j) :
      (Y i (j+L)).1 + (Y i 0).1 = (Y i j).1 + (Y i L).1 :=
    hrect A B t d P ha hb hab ht td dp hp mixed cap (fun k _ => ret k) tests i hi j hj pj
  have line (i : ℕ) (hi : i ≤ P) (j : ℕ) (hj : j < L) (pj : 0 < j) :
      L*(Y i j).1 + j*(Y i 0).1 = L*(Y i 0).1 + j*(Y i L).1 :=
    hline A B t d P ha hb hab ht td dp hp mixed cap (fun k _ => ret k) tests i hi j hj pj
  dsimp only
  intro i hi j pj hj a b r s u v w z _pa _pb _cp _sz _pu _pv _cu _su F G
  have atZero : Y i 0 = (a*t+r,b*t+s) := by
    simpa only [Y,zero_mul,add_zero] using F 0
  have atL : Y i L = (a*(t+L*d)+r,b*(t+L*d)+s) := by
    simpa only [Y,one_mul] using F 1
  have atJ : Y i j = (u*(t+j*d)+w,v*(t+j*d)+z) := by
    simpa only [Y,zero_mul,add_zero] using G 0
  have atJL : Y i (j+L) = (u*(t+(j+L)*d)+w,v*(t+(j+L)*d)+z) := by
    simpa only [Y,one_mul] using G 1
  have rx := rectangle i hi.le j hj pj
  have lx := line i hi.le j hj pj
  have ry : (Y i (j+L)).2 + (Y i 0).2 = (Y i j).2 + (Y i L).2 :=
    rectangle (i+1) hi j hj pj
  have ly : L*(Y i j).2 + j*(Y i 0).2 = L*(Y i 0).2 + j*(Y i L).2 :=
    line (i+1) hi j hj pj
  rw [atJL,atZero,atJ,atL] at rx ry
  rw [atJ,atZero,atL] at lx ly
  obtain ⟨ea,er⟩ := identify (a := a) (r := r) (u := u) (w := w) (t := t) (j := j) pl hd rx lx
  obtain ⟨eb,es⟩ := identify (a := b) (r := s) (u := v) (w := z) (t := t) (j := j) pl hd ry ly
  rw [ea,eb,er,es]

end OMA.R_oeis_a351871_R1_H2_R3_H2_R2_H2_R1
