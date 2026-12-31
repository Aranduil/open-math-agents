import OMAReductions.R_bb6_sheep_map_R1
import Mathlib.Tactic

-- Credit: @PythonProgrammer77
-- The exceptional reset in Daniel Yuan's analysis, using the inverse
-- words of @MattGaiser. Read the word from the last letter backwards.
namespace OMA.R_bb6_sheep_map_R1_H2_R1

-- A finite collection of terminal intervals, independent of the word length.
def H1 : Prop :=
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  ∀ a : ℕ, 2 ≤ a → a < 35 →
    let y := T^[16] (3*2^a+a+3)
    y%4 = 0 ∧ ∃ e : ℕ, 2^e < y ∧ y < 2^(e+1)

-- A stopping-time question on small integers. No exponentials or words.
def H2 : Prop :=
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  ∀ a : ℕ, 35 ≤ a → T^[a/4] (a+3) % 4 = 0

lemma oddA :
    let f := fun (v : ℕ × ℕ) (b : Bool) =>
      if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
    ∀ w : List Bool, (w.foldl f (1,1)).1 % 2 = 1 := by
  intro f w
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases b
    · change (3*(w.foldl f (1,1)).1)%2 = 1; omega
    · change (5*(w.foldl f (1,1)).1)%2 = 1; omega

-- If a power witness exists, every multiple of four we reach is a power.
lemma force :
    let f := fun (v : ℕ × ℕ) (b : Bool) =>
      if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
    let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
      if x%4 = 2 then (5*x+2)/4 else x
    ∀ (w : List Bool) (x k t : ℕ), 5 ≤ x →
      (w.foldl f (1,1)).1 * (x-1) + (w.foldl f (1,1)).2 = 2^k →
      T^[t] x % 4 = 0 → ∃ j : ℕ, T^[t] x = 2^j := by
  intro f T w
  induction w using List.reverseRecOn with
  | nil =>
    intro x k t hx eq _
    change 1*(x-1)+1 = 2^k at eq
    have p : x = 2^k := by omega
    have hk : 2 ≤ k := by
      by_contra! h
      have := Nat.pow_lt_pow_right (a:=2) (by decide) h
      omega
    have hd : 4 ∣ x := p.symm ▸ Nat.pow_dvd_pow 2 hk
    have stay : T x = x := by dsimp [T]; split_ifs <;> omega
    exact ⟨k, (Function.iterate_fixed stay t).trans p⟩
  | append_singleton w b ih =>
    intro x k t hx eq hit
    let A := (w.foldl f (1,1)).1
    let B := (w.foldl f (1,1)).2
    have ho : A%2 = 1 := oddA w
    have cop : Nat.Coprime A 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
    have pos : 0 < A*(x-1) := Nat.mul_pos (by omega) (by omega)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at eq
    cases b
    · change 3*A*(x-1)+2*B = 2^k at eq
      have e : A*(3*(x-1))+2*B = 2^k := by linear_combination eq
      obtain _|k := k
      · rw [pow_zero,mul_assoc] at eq; omega
      rw [pow_succ] at e
      have d : 2 ∣ 3*(x-1) := cop.symm.dvd_of_dvd_mul_left (by omega)
      have step : T x = (3*x-1)/2 := if_pos (by omega)
      cases t with
      | zero => simp only [Function.iterate_zero_apply] at hit; omega
      | succ t =>
        rw [Function.iterate_succ_apply] at hit ⊢
        apply ih (T x) k t (by rw [step]; omega) _ hit
        change A*(T x-1)+B = 2^k
        rw [show 3*(x-1) = (T x-1)*2 by rw [step]; omega, ← mul_assoc] at e
        omega
    · change 5*A*(x-1)+(3*A+4*B) = 2^k at eq
      have e : A*(5*(x-1)+3)+4*B = 2^k := by linear_combination eq
      obtain _|_|k := k
      · rw [pow_zero,mul_assoc] at eq; omega
      · rw [pow_one,mul_assoc] at eq; omega
      rw [pow_succ,pow_succ] at e
      have d : 4 ∣ 5*(x-1)+3 :=
        (cop.symm.pow_left 2).dvd_of_dvd_mul_left (by change 4 ∣ _; omega)
      have step : T x = (5*x+2)/4 := by dsimp [T]; split_ifs <;> omega
      cases t with
      | zero => simp only [Function.iterate_zero_apply] at hit; omega
      | succ t =>
        rw [Function.iterate_succ_apply] at hit ⊢
        apply ih (T x) k t (by rw [step]; omega) _ hit
        change A*(T x-1)+B = 2^k
        rw [show 5*(x-1)+3 = (T x-1)*4 by rw [step]; omega, ← mul_assoc] at e
        omega

-- Each step uses at most two low bits. The contribution from the high
-- part stays positive, even when the low part has already stopped.
lemma liftHigh :
    let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
      if x%4 = 2 then (5*x+2)/4 else x
    ∀ (t b x z : ℕ), 5 ≤ x → 0 < z →
      ∃ u > 0, T^[t] (x + 2^(2*t+b)*z) = T^[t] x + 2^b*u := by
  intro T t
  induction t with
  | zero => intro b x z _ hz; exact ⟨z,hz, by simp⟩
  | succ t ih =>
    intro b x z hx hz
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 2*(t+1)+b = (2*t+b)+2 by omega, pow_add]
    have inc : 5 ≤ T x := by dsimp [T]; split_ifs <;> omega
    obtain ⟨w,hw,e⟩ : ∃ w > 0, T (x + 2^(2*t+b)*2^2*z) = T x + 2^(2*t+b)*w := by
      by_cases p : x%2 = 1
      · refine ⟨6*z,by omega,?_⟩
        rw [show 2^(2*t+b)*2^2*z = 4*(2^(2*t+b)*z) by ring,
            show 2^(2*t+b)*(6*z) = 6*(2^(2*t+b)*z) by ring]
        dsimp [T]; split_ifs <;> omega
      by_cases q : x%4 = 2
      · refine ⟨5*z,by omega,?_⟩
        rw [show 2^(2*t+b)*2^2*z = 4*(2^(2*t+b)*z) by ring,
            show 2^(2*t+b)*(5*z) = 5*(2^(2*t+b)*z) by ring]
        dsimp [T]; split_ifs <;> omega
      · refine ⟨4*z,by omega,?_⟩
        rw [show 2^(2*t+b)*2^2*z = 4*(2^(2*t+b)*z) by ring,
            show 2^(2*t+b)*(4*z) = 4*(2^(2*t+b)*z) by ring]
        dsimp [T]; split_ifs <;> omega
    rw [e]
    exact ih b (T x) w inc hw

lemma bounds :
    let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
      if x%4 = 2 then (5*x+2)/4 else x
    ∀ t x : ℕ, 5 ≤ x → 5 ≤ T^[t] x ∧ T^[t] x ≤ 2^t*x := by
  intro T t x hx
  induction t with
  | zero => simp [hx]
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ, mul_right_comm]
    generalize T^[t] x = y at ih ⊢
    dsimp [T]; split_ifs <;> omega

lemma grows (n : ℕ) (hn : 8 ≤ n) : 4*n+6 < 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

lemma gap (a : ℕ) (ha : 35 ≤ a) :
    2^(a/4)*(a+3) < 2^(a-2*(a/4)) := by
  have h : a+3 < 2^(a/4) := by have := grows (a/4) (by omega); omega
  calc
    _ < 2^(a/4)*2^(a/4) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem main : H1 → H2 → OMA.R_bb6_sheep_map_R1.H2 := by
  intro short long
  unfold OMA.R_bb6_sheep_map_R1.H2
  intro f a k w ha v c _ eq
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  let x := 3*2^a+a+3
  have ex : v.1*(x-1)+v.2 = 2^k := by
    rw [show x-1 = 3*2^a+(a+2) by dsimp [x]; omega, ← eq]
    dsimp [c]; ring
  have h (t : ℕ) (hit : T^[t] x % 4 = 0) : ∃ j : ℕ, T^[t] x = 2^j :=
    force w x k t (by dsimp [x]; omega) ex hit
  by_cases sm : a < 35
  · obtain ⟨stop,e,lo,hi⟩ : T^[16] x % 4 = 0 ∧
        ∃ e : ℕ, 2^e < T^[16] x ∧ T^[16] x < 2^(e+1) := short a ha sm
    obtain ⟨j,ej⟩ := h 16 stop
    rw [ej, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at lo hi
    omega
  let t := a/4
  let b := a-2*t
  let y := T^[t] (a+3)
  have hb : 2 ≤ b := by dsimp [b,t]; omega
  have stop : y%4 = 0 := long a (by omega)
  obtain ⟨u,hu,eu⟩ : ∃ u > 0, T^[t] x = y+2^b*u := by
    rw [show x = a+3 + 2^(2*t+b)*3 by
      rw [show 2*t+b = a by dsimp [b,t]; omega]; dsimp [x]; ring]
    exact liftHigh t b (a+3) 3 (by omega) (by decide)
  have div : 4 ∣ 2^b*u := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hb) _
  obtain ⟨j,ej⟩ := h t (by rw [eu]; omega)
  have le : b ≤ j := by
    apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
    rw [← ej,eu]
    exact le_trans (Nat.le_mul_of_pos_right _ hu) (Nat.le_add_left ..)
  have dv : 2^b ∣ y := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right (2^b) u)).mpr
    rw [← eu,ej]
    exact Nat.pow_dvd_pow 2 le
  have byy : 5 ≤ y ∧ y ≤ 2^t*(a+3) := bounds t _ (by omega)
  exact (Nat.le_of_dvd (by omega : 0 < y) dv).not_gt
    (byy.2.trans_lt (gap a (by omega)))

end OMA.R_bb6_sheep_map_R1_H2_R1
