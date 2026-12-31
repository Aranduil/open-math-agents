import OMAReductions.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1
import Mathlib

/-!
# A finite horizon for BinVal continuation comparisons

Source: Witt's question, H2 of #388231 by @czm111111
Credit: @kumagi

Use integer mutation counts and a triangular evolution, extending
the small-cube annihilator idea from @bigdegenenergy's R1.
The uniform bound is deliberately coarse and allows repeated roots.
-/

namespace OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1_H2_R1
open OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039 Finset
open scoped Classical

/-- A finite sign test for integer recurrences annihilated by shifts
with positive integral roots, without any simplicity assumption. -/
def H1 : Prop :=
  ∀ (B : ℕ) (L : List ℤ) (f : ℕ → ℤ), 2 ≤ B →
    (∀ a ∈ L, 1 ≤ a ∧ a ≤ B) →
    (∀ t, |f t| ≤ (B : ℤ)^(t+2)) →
    L.foldl (fun g a t => g (t+1) - a * g t) f = 0 →
    let N := (fun s => s + B^(s + (2 + 2*L.length) + 1) + 1)^[L.length] 2
    (∀ t, 2 ≤ t → t ≤ N → 0 ≤ f t) → ∀ t, 2 ≤ t → 0 ≤ f t

theorem negate (L : List ℤ) (g : ℕ → ℤ) :
    L.foldl (fun h a t => h (t+1) - a * h t) (-g) =
      -L.foldl (fun h a t => h (t+1) - a * h t) g := by
  induction L generalizing g with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    funext t
    simp
    ring

/-- A strictly negative first difference growing at least geometrically
forces the original sequence to turn negative in bounded time. -/
theorem loss (a : ℤ) (ha : 1 ≤ a) (f g : ℕ → ℤ) (t : ℕ)
    (e : ∀ i, g i = f (i+1) - a * f i)
    (bad : g t < 0) (step : ∀ i ≥ t, g (i+1) ≤ a * g i)
    (k : ℕ) (size : a * f t < k) : f (t+k) < 0 := by
  have pos : 0 < a := by omega
  have run (j : ℕ) :
      g (t+j) ≤ -(a^j) ∧ a * f (t+j) ≤ a^j * (a * f t - j) := by
    induction j with
    | zero => simp; omega
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ,Nat.cast_succ]
      constructor
      · have m := mul_le_mul_of_nonneg_left ih.1 pos.le
        linarith [step (t+j) (by omega)]
      · have h : f (t+j+1) ≤ a^j * (a * f t - j) - a^j := by
          linarith [e (t+j),ih.1,ih.2]
        linarith [mul_le_mul_of_nonneg_left h pos.le]
  have h := lt_of_le_of_lt (run k).2 (mul_neg_of_pos_of_neg
    (pow_pos pos _) (sub_neg.mpr size))
  exact neg_of_mul_neg_right h pos.le

theorem grow (a B : ℤ) (ha : 1 ≤ a) (le : a ≤ B) (b : 2 ≤ B)
    (f : ℕ → ℤ) (k : ℕ) (bound : ∀ t, |f t| ≤ B^(t+k)) (t : ℕ) :
    |f (t+1) - a * f t| ≤ B^(t+(k+2)) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < a by omega)]
  have a' := mul_le_mul_of_nonneg_left (bound t) (by omega : 0 ≤ a)
  have non := pow_nonneg (show 0 ≤ B by omega) (t+k)
  have c : a + B ≤ B * B := by nlinarith
  have h := mul_le_mul_of_nonneg_right c non
  have r := bound (t+1)
  rw [show t+1+k = t+k+1 by omega,pow_succ] at r
  rw [← Nat.add_assoc,pow_add]
  linarith

theorem forward (a b : ℤ) (ha : 1 ≤ a) (le : b ≤ a) (f : ℕ → ℤ)
    (T : ℕ) (h : 0 ≤ f T) (rise : ∀ i ≥ T, a * f i ≤ f (i+1)) :
    ∀ i ≥ T, 0 ≤ f i ∧ b * f i ≤ f (i+1) := by
  have pos (i : ℕ) (hi : T ≤ i) : 0 ≤ f i := by
    induction hi with
    | refl => exact h
    | @step j hj ih => exact (mul_nonneg (by omega : 0 ≤ a) ih).trans (rise j hj)
  exact fun i hi => ⟨pos i hi,(mul_le_mul_of_nonneg_right le (pos i hi)).trans (rise i hi)⟩

theorem stabilize (B K : ℕ) (hb : 2 ≤ B) (L : List ℤ)
    (sort : L.Pairwise (· ≤ ·)) (b : ℤ) (base : 1 ≤ b)
    (roots : ∀ a ∈ L, b ≤ a ∧ a ≤ B)
    (f : ℕ → ℤ) (k : ℕ) (len : k + 2*L.length ≤ K)
    (bound : ∀ t, |f t| ≤ (B : ℤ)^(t+k))
    (kill : L.foldl (fun g a t => g (t+1) - a * g t) f = 0) :
    let T := (fun s => s + B^(s + K + 1) + 1)^[L.length] 2
    0 ≤ f T → ∀ i ≥ T, 0 ≤ f i ∧ b * f i ≤ f (i+1) := by
  induction L generalizing b f k with
  | nil =>
    change f = 0 at kill
    simp [kill]
  | cons a L ih =>
    obtain ⟨ba,ab⟩ := roots a (by simp)
    have ha := base.trans ba
    have small : (2 : ℤ) ≤ B := by exact_mod_cast hb
    let g := fun t => f (t+1) - a * f t
    have k0 : L.foldl (fun h v t => h (t+1) - v * h t) g = 0 := kill
    have bd := grow _ _ ha ab small f k bound
    have sz : k+2 + 2*L.length ≤ K := by rw [List.length_cons] at len; omega
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sort
    specialize ih tail a ha (fun x hx => ⟨first x hx,(roots x (by simp [hx])).2⟩)
    let t := (fun s => s + B^(s + K + 1) + 1)^[L.length] 2
    let d := B^(t+K+1)+1
    rw [List.length_cons,Function.iterate_succ_apply']
    change 0 ≤ f (t + B^(t+K+1)+1) → _
    rw [Nat.add_assoc]
    intro h
    by_cases pos : 0 ≤ g t
    · have e := ih g (k+2) sz bd k0 pos
      apply forward a b ha ba _ _ h
      intro i hi
      exact sub_nonneg.mp (e i (le_trans (Nat.le_add_right _ _) hi)).1
    have en := ih (-g) (k+2) sz (by intro i; simpa using bd i)
      (by rw [negate,k0,neg_zero]) (by change 0 ≤ -g t; omega)
    have fall (i) (hi : t ≤ i) : g (i+1) ≤ a * g i := by
      simpa using (en i hi).2
    have size : a * f t < d := by
      have c := (le_abs_self _).trans (bound t)
      have b1 : (1:ℤ) ≤ B := by omega
      have c' := c.trans (pow_le_pow_right₀ b1 (show t+k ≤ t+K by omega))
      have z := (mul_le_mul_of_nonneg_left c' (by omega : 0 ≤ a)).trans
        (mul_le_mul_of_nonneg_right ab (by positivity))
      unfold d
      push_cast
      rw [pow_succ]
      linarith
    exact (not_lt.mpr h (loss a ha f g t (fun _ => rfl) (lt_of_not_ge pos) fall d size)).elim

theorem cutoff : H1 := by
  intro B L f hb root bound kill T test t ht
  let M := L.mergeSort (fun a b => decide (a ≤ b))
  have perm : M.Perm L := List.mergeSort_perm _ _
  have sort : M.Pairwise (· ≤ ·) := by
    simpa [M] using List.pairwise_mergeSort (le := fun a b : ℤ => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) L
  have k : M.foldl (fun g a t => g (t+1) - a * g t) f = 0 := by
    rw [perm.foldl_eq' _ f,kill]
    intro x _ y _ g
    funext i
    ring
  have start : 2 ≤ T := by
    unfold T
    generalize L.length = m
    suffices ∀ j, 2 ≤ (fun s => s + B^(s + (2 + 2*m) + 1) + 1)^[j] 2 from this m
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply']; omega
  by_cases short : t ≤ T
  · exact test t ht short
  have e := stabilize B (2+2*L.length) hb M sort 1 le_rfl
    (fun a h => root a (perm.mem_iff.mp h)) f 2 (by rw [perm.length_eq]) bound k
  rw [perm.length_eq] at e
  exact (e (test T start le_rfl) t (le_of_not_ge short)).1

/-- A practical sufficient check before the uniform bound. At one
index test all prefix differences, in any order of the factors. -/
lemma early_stop (L : List ℤ) (roots : ∀ a ∈ L, 0 ≤ a) (f : ℕ → ℤ)
    (kill : L.foldl (fun h a t => h (t+1) - a * h t) f = 0)
    (T : ℕ) (initial : ∀ P Q : List ℤ, L = P ++ Q →
      0 ≤ P.foldl (fun h a t => h (t+1) - a * h t) f T) :
    ∀ t ≥ T, 0 ≤ f t := by
  induction L generalizing f with
  | nil =>
    change f = 0 at kill
    simp [kill]
  | cons a L ih =>
    have non := ih (fun x h => roots x (by simp [h])) (fun t => f (t+1) - a * f t)
      kill (fun P Q e => initial (a::P) Q (by rw [e]; rfl))
    intro t ht
    induction ht with
    | refl => exact initial [] _ rfl
    | @step t ht h =>
      exact (mul_nonneg (roots a (by simp)) h).trans (sub_nonneg.mp (non t ht))

/-- Eliminate a maximal state by a shift. The differences satisfy the
same evolution, so every linear observation uses the same roots. -/
theorem eliminate {X : Type} [Fintype X] (m : X → X → ℤ) (s : X → X → X)
    (b : X → ℝ) (up : ∀ x y, s x y ≠ x → b x < b (s x y))
    (D : ℤ) (nn : ∀ x y, 0 ≤ m x y) (tot : ∀ x, ∑ y, m x y = D)
    (diag : ∀ x, s x x = x ∧ 1 ≤ m x x)
    (φ : (X → ℤ) → ℤ) (zero : φ 0 = 0)
    (lin : ∀ (u v : X → ℤ) (a : ℤ), φ (fun x => u x - a * v x) = φ u - a * φ v)
    (F : Finset X) (W : ℕ → X → ℤ)
    (recW : ∀ t x, W (t+1) x = ∑ y, m x y * W t (s x y))
    (outside : ∀ x ∉ F, ∀ t, W t x = 0) :
    ∃ L : List ℤ, L.length = F.card ∧ (∀ a ∈ L, 1 ≤ a ∧ a ≤ D) ∧
      L.foldl (fun h a t => h (t+1) - a * h t) (fun t => φ (W t)) = 0 := by
  induction F using Finset.strongInductionOn generalizing W with
  | _ F ih =>
    by_cases h : F.Nonempty
    · obtain ⟨x,hx,high⟩ := exists_max_image F b h
      let c := fun y => if s x y = x then m x y else 0
      let a := ∑ y, c y
      have c0 (y) : 0 ≤ c y := by unfold c; split; exact nn x y; exact le_rfl
      have lo : 1 ≤ a := by
        have u : 1 ≤ c x := by simpa [c,(diag x).1] using (diag x).2
        exact u.trans (single_le_sum (f := c) (fun y _ => c0 y) (mem_univ x))
      have hi : a ≤ D := by
        rw [← tot x]
        exact sum_le_sum fun y _ => by unfold c; split; exact le_rfl; exact nn x y
      let Z := fun (t : ℕ) (z : X) => W (t+1) z - a * W t z
      have shift (t z) : Z (t+1) z = ∑ y, m z y * Z t (s z y) := by
        change W (t+1+1) z - a * W (t+1) z = _
        rw [recW (t+1) z,recW t z,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by unfold Z; ring
      have vanish (z) (hz : z ∉ F.erase x) (t) : Z t z = 0 := by
        by_cases e : z = x
        · subst z
          unfold Z
          rw [sub_eq_zero,recW]
          change _ = (∑ y, c y) * W t x
          rw [sum_mul]
          refine sum_congr rfl fun y _ => ?_
          by_cases fix : s x y = x
          · simp [c,fix]
          have out : s x y ∉ F := fun q => (up x y fix).not_ge (high _ q)
          simp [c,fix,outside _ out t]
        have out : z ∉ F := fun f => hz (mem_erase.mpr ⟨e,f⟩)
        simp [Z,outside _ out]
      obtain ⟨L,len,r,k⟩ := ih _ (erase_ssubset hx) Z shift vanish
      refine ⟨a :: L,by rw [List.length_cons,len,card_erase_add_one hx],?_,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|l
        · exact ⟨lo,hi⟩
        exact r q l
      · change L.foldl _ (fun t => φ (W (t+1)) - a * φ (W t)) = 0
        simp_rw [← lin]
        exact k
    · refine ⟨[],by simp [not_nonempty_iff_eq_empty.mp h],by simp,?_⟩
      have e : ∀ t, W t = 0 := fun t => funext fun x => outside x (fun hx => h ⟨x,hx⟩) t
      exact funext fun t => (congrArg φ (e t)).trans zero

variable {n : ℕ}

/-- The highest differing coordinate separates any two strings.
The geometric sum estimate follows the parent reduction. -/
theorem separated : Function.Injective (@binVal n) := by
  intro x y eq
  by_contra ne
  let S := univ.filter fun i => x i ≠ y i
  have ns : S.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let k := S.max' ns
  have hk : k ∈ S := max'_mem _ ns
  have sub : (S.erase k).image Fin.val ⊆ range k.val := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨u,v⟩ := mem_erase.mp hi
    exact mem_range.mpr (show i < k from lt_of_le_of_ne (le_max' S i v) u)
  have small : ∑ i ∈ S.erase k, (2:ℝ)^i.val < (2:ℝ)^k.val := by
    have h := sum_le_sum_of_subset_of_nonneg sub (f := fun j => (2:ℝ)^j)
      (fun _ _ _ => by positivity)
    rw [sum_image Fin.val_injective.injOn] at h
    refine h.trans_lt ?_
    linarith only [geom_sum_mul (2:ℝ) k.val]
  let d := fun i : Fin n => (if x i then (2:ℝ)^i.val else 0) -
    (if y i then (2:ℝ)^i.val else 0)
  have z : ∑ i ∈ S, d i = 0 := by
    have e : ∑ i, d i = 0 := by
      unfold d
      rw [sum_sub_distrib,sub_eq_zero]
      exact eq
    rw [← e]
    exact sum_subset (subset_univ S) (by
      intro i _ hi
      have h : x i = y i := by by_contra h; exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [d,h])
  have h (i) (hi : i ∈ S) : |d i| = (2:ℝ)^i.val := by
    have hi' := (mem_filter.mp hi).2
    unfold d
    cases e : x i <;> cases f : y i <;> simp [e,f,abs_of_pos (by positivity : 0 < (2:ℝ)^i.val)] at hi' ⊢
  have t := abs_sum_le_sum_abs d (S.erase k)
  rw [sum_erase_eq_sub hk,z,zero_sub,abs_neg,h k hk,
    sum_congr rfl (fun i hi => h i (mem_of_mem_erase hi))] at t
  exact small.not_ge t

theorem scaled (hn : 4 ≤ n) :
    let m := fun (x y : Fin n → Bool) => ∏ i, if x i = y i then (n:ℤ)-1 else 1
    (∀ x y, 0 ≤ m x y) ∧ (∀ x, ∑ y, m x y = (n:ℤ)^n) ∧
    (∀ x, 1 ≤ m x x) ∧ ∀ x y, (m x y : ℝ) = (n:ℝ)^n * mutProb (1/n) x y := by
  intro m
  refine ⟨fun x y => prod_nonneg (fun _ _ => by split <;> omega),?_,?_,?_⟩
  · intro x
    unfold m
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
      (fun i b => if x i = b then (n:ℤ)-1 else 1)]
    have h (i : Fin n) : (∑ b : Bool, if x i = b then (n:ℤ)-1 else 1) = n := by
      cases x i <;> simp
    simp only [h]
    simp
  · intro x
    simp only [m,ite_true,prod_const,card_univ,Fintype.card_fin]
    exact one_le_pow₀ (by omega)
  · intro x y
    have pos : (n:ℝ) ≠ 0 := by positivity
    have e : (n:ℝ)^n = ∏ _i : Fin n, (n:ℝ) := by simp
    unfold m mutProb
    rw [e,← prod_mul_distrib,Int.cast_prod]
    apply prod_congr rfl
    intro i _
    by_cases h : x i = y i <;> simp [h] <;> field_simp

/-- A generic upper triangular stochastic kernel, after clearing
denominators. Compare two first decisions with a common continuation. -/
theorem finite_test {X : Type} [Fintype X] (cut : H1)
    (m : X → X → ℤ) (s q : X → X → X) (b : X → ℝ)
    (up : ∀ x y, s x y ≠ x → b x < b (s x y))
    (D : ℕ) (hd : 1 ≤ D)
    (nn : ∀ x y, 0 ≤ m x y) (tot : ∀ x, ∑ y, m x y = D)
    (diag : ∀ x, s x x = x ∧ 1 ≤ m x x)
    (A : Finset X) (W : ℕ → X → ℤ) (init : ∀ x, |W 0 x| ≤ 1)
    (recW : ∀ t x, W (t+1) x = ∑ y, m x y * W t (s x y)) :
    let B := 2 + D + 2 * Fintype.card X
    let N := (fun i => i + B^(i + (2 + 2*Fintype.card X) + 1) + 1)^[Fintype.card X] 2
    let score := fun (g : X → X → X) (t : ℕ) => ∑ x ∈ A, ∑ y, m x y * W t (g x y)
    (∀ t, 2 ≤ t → t ≤ N → score s t ≤ score q t) →
      ∀ t, 2 ≤ t → score s t ≤ score q t := by
  intro B N score test
  let φ := fun u : X → ℤ => ∑ x ∈ A, ∑ y, m x y * (u (q x y) - u (s x y))
  have lin (u v : X → ℤ) (a : ℤ) :
      φ (fun z => u z - a * v z) = φ u - a * φ v := by
    unfold φ
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have eq (t) : φ (W t) = score q t - score s t := by
    simp only [φ,score,mul_sub,sum_sub_distrib]
  obtain ⟨L,len,roots,kill⟩ := eliminate m s b up D nn tot diag φ
    (by simp [φ]) lin univ W recW (by simp)
  rw [card_univ] at len
  have bp : 2 ≤ B := by unfold B; omega
  have db : (D:ℤ) ≤ B := by unfold B; omega
  have wbound (t : ℕ) (z : X) : |W t z| ≤ (B:ℤ)^t := by
    induction t generalizing z with
    | zero => simpa using init z
    | succ t ih =>
      rw [recW]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ y, m z y * (B:ℤ)^t := sum_le_sum (fun y _ => by
          rw [abs_mul,abs_of_nonneg (nn z y)]
          exact mul_le_mul_of_nonneg_left (ih _) (nn z y))
        _ ≤ _ := by
          rw [← sum_mul,tot,pow_succ,mul_comm]
          exact mul_le_mul_of_nonneg_left db (by positivity)
  have bound (t) : |φ (W t)| ≤ (B:ℤ)^(t+2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ A, ((D:ℤ) * ((B:ℤ)^t + (B:ℤ)^t)) := by
        apply sum_le_sum
        intro x _
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [← tot x,sum_mul]
        exact sum_le_sum fun y _ => by
          rw [abs_mul,abs_of_nonneg (nn x y)]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (wbound _ _) (wbound _ _))) (nn x y)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have small : 2 * (A.card : ℤ) ≤ B := by
          have := card_le_univ A
          unfold B
          omega
        have le := mul_le_mul small db (Nat.cast_nonneg D) (Nat.cast_nonneg B)
        linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ (B:ℤ)^t by positivity),
          show (B:ℤ)^(t+2) = (B:ℤ)^t * (B:ℤ)^2 by rw [pow_add]]
  have h := cut B L (fun t => φ (W t)) bp
    (fun a ha => ⟨(roots a ha).1,(roots a ha).2.trans db⟩) bound kill
  rw [len] at h
  simp only [eq,sub_nonneg] at h
  exact h test

/-- All subset comparisons, including ties, admit small integer weights. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
    ∃ z : Fin n → ℕ, (∀ i, z i ≤ (2^n * 2^n) * (4*n+1)^n) ∧
      ∀ x y, linear w x ≤ linear w y ↔
        linear (fun i => (z i : ℝ)) x ≤ linear (fun i => (z i : ℝ)) y

theorem one (w : Fin n → ℝ) (i : Fin n) :
    linear w (fun j => decide (j = i)) = w i := by simp [linear]

theorem empty (w : Fin n → ℝ) : linear w (fun _ => false) = 0 := by simp [linear]

/-- Simultaneous approximation after normalizing by a largest
coordinate. A collision gives a nonzero integral weak direction. -/
theorem boxes (u : Fin n → ℝ) (j : Fin n) (unit : u j = 1)
    (lo : ∀ i, 0 ≤ u i) (hi : ∀ i, u i ≤ 1) (K : ℕ) (hk : 0 < K) :
    ∃ (z : Fin n → ℕ) (d : ℝ), 0 < d ∧ 0 < z j ∧ (∀ i, z i ≤ K^n) ∧
      ∀ i, |(K:ℝ) * ((z i : ℝ) - d * u i)| ≤ 1 := by
  let f := fun (a : ℕ) i => ⌊(a:ℝ) * u i⌋₊
  let r := fun (a : ℕ) i => (K:ℝ) * ((a:ℝ) * u i - f a i)
  have rn (a i) : 0 ≤ r a i :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) (lo i))))
  have bound (a i) : ⌊r a i⌋₊ < K := by
    rw [Nat.floor_lt (rn a i)]
    apply mul_lt_of_lt_one_right (by positivity)
    unfold f
    linarith [Nat.lt_floor_add_one ((a:ℝ) * u i)]
  let box : Fin (K^n+1) → Fin n → Fin K :=
    fun a i => ⟨⌊r a.val i⌋₊,bound a.val i⟩
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  obtain ⟨a,b,lt,e⟩ : ∃ a b, a < b ∧ box a = box b := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,eq⟩
    exact ⟨b,a,h,eq.symm⟩
  have ab : (a.val:ℝ) < b.val := by exact_mod_cast (show a.val < b.val from lt)
  refine ⟨fun i => f b.val i - f a.val i,b.val - (a.val:ℝ),sub_pos.mpr ab,?_,?_,?_⟩
  · simpa [f,unit] using (Nat.sub_pos_of_lt (show a.val < b.val from lt))
  · intro i
    have l : f b.val i ≤ b.val := by
      have t := Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg b.val) (hi i))
      simpa [f] using t
    exact (Nat.sub_le _ _).trans (l.trans (Nat.le_of_lt_succ b.isLt))
  · intro i
    have m : f a.val i ≤ f b.val i :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right ab.le (lo i))
    have same : ⌊r a.val i⌋₊ = ⌊r b.val i⌋₊ :=
      congrArg Fin.val (congrFun e i)
    have s := Nat.floor_le (rn a.val i)
    have t := Nat.lt_floor_add_one (r a.val i)
    rw [same] at s t
    have v : |r a.val i - r b.val i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le (rn b.val i),Nat.lt_floor_add_one (r b.val i)]
    rw [Nat.cast_sub m]
    convert v using 2
    unfold r
    ring

theorem direction (w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i) (pos : ∃ i, 0 < w i) :
    ∃ z : Fin n → ℕ, (∃ i, 0 < z i) ∧ (∀ i, z i ≤ (4*n+1)^n) ∧
      ∀ x y, linear w x ≤ linear w y →
        linear (fun i => (z i : ℝ)) x ≤ linear (fun i => (z i : ℝ)) y := by
  obtain ⟨i,hi⟩ := pos
  obtain ⟨j,_,maxi⟩ := exists_max_image univ w ⟨i,mem_univ i⟩
  have hj := hi.trans_le (maxi i (mem_univ i))
  let K := 4*n+1
  let u := fun l => w l / w j
  obtain ⟨z,d,hd,zj,bound,approx⟩ := boxes u j (div_self hj.ne')
    (fun l => div_nonneg (nn l) hj.le) (fun l => (div_le_one hj).mpr (maxi _ (mem_univ l)))
    K (by unfold K; omega)
  refine ⟨z,⟨j,zj⟩,bound,?_⟩
  let g := linear fun i => (z i : ℝ)
  have close (x) : |(K:ℝ) * (g x - d / w j * linear w x)| ≤ n := by
    unfold g linear
    rw [mul_sum,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := by
        apply sum_le_sum
        intro l _
        split
        · have e : d / w j * w l = d * u l := by unfold u; ring
          rw [e]
          exact approx l
        simp
      _ = _ := by simp
  have integral (x) : ∃ k : ℕ, g x = k := by
    refine ⟨∑ l, if x l then z l else 0,?_⟩
    simp [g,linear]
  intro x y h
  change g x ≤ g y
  by_contra! fail
  have gap : g y + 1 ≤ g x := by
    obtain ⟨a,ha⟩ := integral x
    obtain ⟨b,hb⟩ := integral y
    rw [ha,hb] at fail
    rw [ha,hb]
    exact_mod_cast (show b+1 ≤ a from by exact_mod_cast fail)
  have e := mul_le_mul_of_nonneg_left h (div_pos hd hj).le
  have r := (abs_le.mp (close x)).2
  have s := (abs_le.mp (close y)).1
  have t : 2 * (n:ℝ) < K := by unfold K; push_cast; linarith
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) K)]

theorem lin_sub (w v : Fin n → ℝ) (d : ℝ) (x) :
    linear (fun i => w i - d * v i) x = linear w x - d * linear v x := by
  unfold linear
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by cases x i <;> simp

theorem lin_add (z u : Fin n → ℕ) (x) :
    linear (fun i => ((z i + u i : ℕ) : ℝ)) x =
      linear (fun i => (z i : ℝ)) x + linear (fun i => (u i : ℝ)) x := by
  unfold linear
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases x i <;> simp

/-- Subtract the largest possible multiple of the weak direction.
At least one strict comparison turns into a tie, and no comparison
reverses. Add the integral directions without scaling at the end. -/
theorem compress (S : Finset ((Fin n → Bool) × (Fin n → Bool)))
    (w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (mem : ∀ x y, (x,y) ∈ S ↔ linear w x < linear w y) :
    ∃ z : Fin n → ℕ, (∀ i, z i ≤ S.card * (4*n+1)^n) ∧
      ∀ x y, linear w x ≤ linear w y ↔
        linear (fun i => (z i : ℝ)) x ≤ linear (fun i => (z i : ℝ)) y := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases pos : ∃ i, 0 < w i
    · obtain ⟨z,⟨j,hj⟩,bound,weak⟩ := direction w nn pos
      let v := fun i => (z i : ℝ)
      let f := linear w
      let g := linear v
      let U := univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => g p.1 < g p.2
      have hu : U.Nonempty := by
        refine ⟨(fun _ => false,fun l => decide (l = j)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        simp only [g,empty,one,v]
        exact_mod_cast hj
      let ratio := fun p : (Fin n → Bool) × (Fin n → Bool) =>
        (f p.2 - f p.1) / (g p.2 - g p.1)
      obtain ⟨⟨a,b⟩,hab,least⟩ := exists_min_image U ratio hu
      have gab : g a < g b := (mem_filter.mp hab).2
      have fab : f a < f b := lt_of_not_ge (fun h => gab.not_ge (weak b a h))
      let d := ratio (a,b)
      have dp : 0 < d := div_pos (sub_pos.mpr fab) (sub_pos.mpr gab)
      let r := fun i => w i - d * v i
      have formula (x) : linear r x = f x - d * g x := lin_sub w v d x
      have keep (x y) (h : f x ≤ f y) : linear r x ≤ linear r y := by
        rw [formula,formula]
        rcases (show g x ≤ g y from weak x y h).eq_or_lt with e|e
        · rw [e]; exact by linarith
        have m : d ≤ (f y - f x) / (g y - g x) :=
          least (x,y) (mem_filter.mpr ⟨mem_univ _,e⟩)
        linarith [(le_div_iff₀ (sub_pos.mpr e)).mp m]
      have tie : linear r a = linear r b := by
        have e : d * (g b - g a) = f b - f a := div_mul_cancel₀ _ (sub_pos.mpr gab).ne'
        rw [formula,formula]
        linarith
      have rn (i) : 0 ≤ r i := by
        have h : linear w (fun _ => false) ≤ linear w (fun l => decide (l=i)) := by
          rw [empty,one]; exact nn i
        simpa only [empty,one] using keep _ _ h
      let T := univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
        linear r p.1 < linear r p.2
      have tm (x y) : (x,y) ∈ T ↔ linear r x < linear r y := by simp [T]
      have sub : T ⊂ S := by
        constructor
        · rintro ⟨x,y⟩ h
          exact (mem x y).mpr (lt_of_not_ge fun e => ((tm x y).mp h).not_ge (keep y x e))
        exact fun h => ((tm a b).mp (h ((mem a b).mpr fab))).ne tie
      obtain ⟨u,bu,order⟩ := ih T sub r rn tm
      let q := linear fun i => (u i : ℝ)
      refine ⟨fun i => z i + u i,?_,?_⟩
      · intro i
        have e := Nat.mul_le_mul_right ((4*n+1)^n) (card_lt_card sub)
        rw [Nat.succ_mul] at e
        exact (Nat.add_le_add (bound i) (bu i)).trans (by rwa [add_comm])
      intro x y
      rw [lin_add,lin_add]
      constructor
      · exact fun h => add_le_add (weak x y h) ((order x y).mp (keep x y h))
      intro h
      by_contra! rev
      have gz : g y ≤ g x := weak y x rev.le
      have qu : q y ≤ q x := (order y x).mp (keep y x rev.le)
      change g x + q x ≤ g y + q y at h
      have eg : g x = g y := by linarith
      have er := (order x y).mpr (show q x ≤ q y by linarith)
      rw [formula,formula,eg] at er
      exact rev.not_ge (by change f x ≤ f y; linarith)
    · have wz : w = fun _ => 0 := funext fun i =>
        le_antisymm (not_lt.mp fun h => pos ⟨i,h⟩) (nn i)
      exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [wz]⟩

theorem integral : H2 := by
  intro n w nn
  let S := univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => linear w p.1 < linear w p.2
  obtain ⟨z,b,order⟩ := compress S w nn (by simp [S])
  have c : S.card ≤ 2^n * 2^n := by simpa using card_le_univ S
  exact ⟨z,fun i => (b i).trans (Nat.mul_le_mul_right _ c),order⟩

/-- The sole remaining question. For each fixed dimension this tests
bounded natural weights, subsets of a finite cube and a bounded range
of times. The recurrence and all scores use integer arithmetic. -/
def H3 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ z : Fin n → ℕ, (∀ i, 0 < z i) → Monotone z →
  (∀ i, z i ≤ (2^n * 2^n) * (4*n+1)^n) →
  ∀ A : Finset (Fin n → Bool),
    (∀ (x : Fin n → Bool) (i : Fin n), x i = true →
      (fun k => if k = i then false else x k) ∈ A → x ∈ A) →
    (∀ (x : Fin n → Bool) (i j : Fin n), z j ≤ z i → x i = true → x j = false →
      (x ∘ Equiv.swap i j) ∈ A → x ∈ A) →
    let m := fun (x y : Fin n → Bool) => ∏ i, if x i = y i then (n:ℤ)-1 else 1
    let pick := fun (u : Fin n → ℕ) (x y : Fin n → Bool) =>
      if (∑ i, if x i then u i else 0) ≤ (∑ i, if y i then u i else 0) then y else x
    let s := pick (fun i => 2^i.val)
    let W := Nat.rec (motive := fun _ => (Fin n → Bool) → ℤ)
      (fun x => if x = (fun _ => true) then 1 else 0)
      (fun _ v x => ∑ y, m x y * v (s x y))
    let score := fun (u : Fin n → ℕ) (t : ℕ) =>
      ∑ x ∈ A, ∑ y, m x y * W t (pick u x y)
    let B := 2 + n^n + 2 * 2^n
    let N := (fun i => i + B^(i + (2 + 2*2^n) + 1) + 1)^[2^n] 2
    ∀ t : ℕ, 2 ≤ t → t ≤ N → score (fun i => 2^i.val) t ≤ score z t

theorem nat_linear (z : Fin n → ℕ) (x : Fin n → Bool) :
    linear (fun i => (z i : ℝ)) x = ((∑ i, if x i then z i else 0 : ℕ) : ℝ) := by
  simp [linear]

theorem bridge (cut : H1) (hn : 4 ≤ n) (A : Finset (Fin n → Bool))
    (w : Fin n → ℝ) (z : Fin n → ℕ)
    (ord : ∀ x y, linear w x ≤ linear w y ↔
      linear (fun i => (z i : ℝ)) x ≤ linear (fun i => (z i : ℝ)) y)
    (V : ℕ → (Fin n → Bool) → ℝ)
    (init : ∀ x, V 0 x = if x = (fun _ => true) then 1 else 0)
    (recV : ∀ r x, V (r+1) x =
        ∑ y, mutProb (1/n) x y * (if binVal x ≤ binVal y then V r y else V r x)) :
    (∀ r : ℕ, 2 ≤ r →
      let score := fun (f : (Fin n → Bool) → ℝ) =>
        ∑ x ∈ A, ∑ y, mutProb (1/n) x y * (if f x ≤ f y then V r y else V r x)
      score binVal ≤ score (linear w)) ↔
    let m := fun (x y : Fin n → Bool) => ∏ i, if x i = y i then (n:ℤ)-1 else 1
    let pick := fun (u : Fin n → ℕ) (x y : Fin n → Bool) =>
      if (∑ i, if x i then u i else 0) ≤ (∑ i, if y i then u i else 0) then y else x
    let s := pick (fun i => 2^i.val)
    let W := Nat.rec (motive := fun _ => (Fin n → Bool) → ℤ)
      (fun x => if x = (fun _ => true) then 1 else 0)
      (fun _ v x => ∑ y, m x y * v (s x y))
    let score := fun (u : Fin n → ℕ) (t : ℕ) =>
      ∑ x ∈ A, ∑ y, m x y * W t (pick u x y)
    let B := 2 + n^n + 2 * 2^n
    let N := (fun i => i + B^(i + (2 + 2*2^n) + 1) + 1)^[2^n] 2
    ∀ t : ℕ, 2 ≤ t → t ≤ N → score (fun i => 2^i.val) t ≤ score z t := by
  let m := fun (x y : Fin n → Bool) => ∏ i, if x i = y i then (n:ℤ)-1 else 1
  let pick := fun (u : Fin n → ℕ) (x y : Fin n → Bool) =>
    if (∑ i, if x i then u i else 0) ≤ (∑ i, if y i then u i else 0) then y else x
  let b : Fin n → ℕ := fun i => 2^i.val
  let s := pick b
  let W := Nat.rec (motive := fun _ => (Fin n → Bool) → ℤ)
    (fun x => if x = (fun _ => true) then 1 else 0)
    (fun _ v x => ∑ y, m x y * v (s x y))
  let D := (n:ℝ)^n
  obtain ⟨nn,tot,dg,sc⟩ := scaled hn
  have cast (x y) : (m x y : ℝ) = D * mutProb (1/n) x y := sc x y
  have bin (x) : binVal x = linear (fun i => (b i : ℝ)) x := by simp [binVal,b]
  have choose (x y) : s x y = if binVal x ≤ binVal y then y else x := by
    simp only [s,pick,bin,nat_linear,Nat.cast_le]
  have other (x y) : pick z x y = if linear w x ≤ linear w y then y else x := by
    simp only [pick,ord,nat_linear,Nat.cast_le]
  have recW (t x) : W (t+1) x = ∑ y, m x y * W t (s x y) := rfl
  have W0 (x) : W 0 x = if x = (fun _ => true) then 1 else 0 := rfl
  have link (t x) : (W t x : ℝ) = D^t * V t x := by
    induction t generalizing x with
    | zero => simp [W0,init]
    | succ t ih =>
      rw [recW,recV,Int.cast_sum,mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Int.cast_mul,cast,ih,choose,pow_succ]
      split <;> ring
  let value := fun (f : (Fin n → Bool) → ℝ) (t : ℕ) =>
    ∑ x ∈ A, ∑ y, mutProb (1/n) x y * (if f x ≤ f y then V t y else V t x)
  let count := fun (u : Fin n → ℕ) (t : ℕ) => ∑ x ∈ A, ∑ y, m x y * W t (pick u x y)
  have scale (u : Fin n → ℕ) (f : (Fin n → Bool) → ℝ)
      (e : ∀ x y, pick u x y = if f x ≤ f y then y else x) (t : ℕ) :
      (count u t : ℝ) = D^(t+1) * value f t := by
    unfold count value
    simp only [Int.cast_sum,Int.cast_mul,mul_sum,cast,link,e]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [pow_succ]
    split <;> ring
  have cmp (t : ℕ) : value binVal t ≤ value (linear w) t ↔ count b t ≤ count z t := by
    rw [← mul_le_mul_iff_right₀ (show 0 < D^(t+1) by unfold D; positivity),
      ← scale b binVal choose,← scale z (linear w) other,Int.cast_le]
  constructor
  · exact fun h t ht _ => (cmp t).mp (h t ht)
  intro h t ht
  apply (cmp t).mpr
  have up (x y) (ne : s x y ≠ x) : binVal x < binVal (s x y) := by
    rw [choose] at ne ⊢
    by_cases le : binVal x ≤ binVal y
    · rw [if_pos le] at ne ⊢
      exact lt_of_le_of_ne le (fun e => ne (separated e).symm)
    · exact (ne (if_neg le)).elim
  have sum (x) : ∑ y, m x y = (↑(n^n : ℕ) : ℤ) := by simpa [m] using tot x
  have card : Fintype.card (Fin n → Bool) = 2^n := by simp
  have test := finite_test cut m s (pick z) binVal up (n^n) (by exact Nat.one_le_pow _ _ (by omega))
    nn sum (fun x => ⟨by simp [choose],dg x⟩) A W
    (fun x => by rw [W0]; split <;> norm_num) recW
  rw [card] at test
  exact test h t ht

theorem main : H1 → H2 → H3 → OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1.H2 := by
  intro cut small check n hn w pos sorted A add move p V init recV
  obtain ⟨z,bd,order⟩ := small n w (fun i => (pos i).le)
  have cmp (i j : Fin n) : w i ≤ w j ↔ z i ≤ z j := by
    simpa only [one,Nat.cast_le] using order (fun l => decide (l=i)) (fun l => decide (l=j))
  have zp (i : Fin n) : 0 < z i := by
    have e := order (fun l => decide (l=i)) (fun _ => false)
    rw [one,empty,one,empty] at e
    have h := mt e.mpr (pos i).not_ge
    exact_mod_cast lt_of_not_ge h
  apply (bridge cut hn A w z order V init recV).mpr
  exact check n hn z zp (fun i j h => (cmp i j).mp (sorted h)) bd A add
    (fun x i j h => move x i j ((cmp j i).mpr h))

/-- The finite comparison is also necessary. -/
theorem exact_split : OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun orig => ⟨cutoff,integral,?_⟩,fun h => main h.1 h.2.1 h.2.2⟩
  intro n hn z zp zm _ A add move
  let w := fun i => (z i : ℝ)
  let V := Nat.rec (motive := fun _ => (Fin n → Bool) → ℝ)
    (fun x => if x = (fun _ => true) then 1 else 0)
    (fun _ v x => ∑ y, mutProb (1/n) x y * (if binVal x ≤ binVal y then v y else v x))
  have recV (r x) : V (r+1) x =
      ∑ y, mutProb (1/n) x y * (if binVal x ≤ binVal y then V r y else V r x) := rfl
  apply (bridge cutoff hn A w z (fun _ _ => Iff.rfl) V (fun _ => rfl) recV).mp
  exact orig n hn w (fun i => by unfold w; exact_mod_cast zp i)
    (fun i j h => Nat.cast_le.mpr (zm h)) A add
    (fun x i j h => move x i j (Nat.cast_le.mp h)) V (fun _ => rfl) recV

end OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1_H2_R1
