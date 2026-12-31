import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3

/-! An injective shortcut orbit with one subcritical growth window
automatically meets the registered window-dispersion condition. A remaining
failure must have faster-than-linear sampled maxima at every admissible scale.
No finite seed or orbit search is used. -/
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3_H1_R1

private theorem quotient_count (f : ℕ → ℕ) (m q B : ℕ) (hq : 0 < q)
    (hinj : Function.Injective f) (hbound : ∀ i < m, f i < q*B) (r : ℕ) :
    ((Finset.range m).filter (fun i => f i%q=r)).card ≤ B := by
  classical
  let S := (Finset.range m).filter (fun i => f i%q=r)
  have hI : Set.InjOn (fun i=>f i/q) ↑S := by
    intro i hi j hj he
    change f i/q=f j/q at he
    have hir := (Finset.mem_filter.mp (show i∈S from hi)).2
    have hjr := (Finset.mem_filter.mp (show j∈S from hj)).2
    apply hinj
    calc
      f i = f i%q+q*(f i/q) := (Nat.mod_add_div _ _).symm
      _ = f j%q+q*(f j/q) := by rw [hir,hjr,he]
      _ = f j := Nat.mod_add_div _ _
  have hS : S.image (fun i=>f i/q)⊆Finset.range B := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have him := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    simpa only [Nat.mul_comm B q] using hbound i him
  have hcard := Finset.card_le_card hS
  rw [Finset.card_image_of_injOn hI,Finset.card_range] at hcard
  exact hcard

/-- An injective sampled orbit inside q*B has at most B starts for each
residue modulo q. Any exact budget gives the registered dispersion certificate. -/
theorem subcritical_witness (F : ℕ→ℕ) (n k m B : ℕ) (hk : 0<k) (hm : 0 < m)
    (hbudget : B*3^(27*k) < m*2^(17*k))
    (hinj : Function.Injective (fun i : ℕ=>F^[i] n))
    (hbound : ∀ i < m, F^[27*k*i] n<2^(27*k)*B) :
    ∃ k m B : ℕ, 0<k ∧ 0 < m ∧ B*3^(27*k) < m*2^(17*k) ∧
      ∀ r<2^(27*k), ((Finset.range m).filter
        (fun i=>F^[27*k*i] n%2^(27*k)=r)).card ≤ B := by
  refine ⟨k,m,B,hk,hm,hbudget,?_⟩
  intro r hr
  let f := fun i : ℕ=> F^[27*k*i] n
  have hf : Function.Injective f := by
    intro i j h
    have he : 27*k*i=27*k*j := hinj h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<27*k) he
  exact quotient_count f _ _ _ (by positivity) hf hbound r

def H1 : Prop :=
  let F := (fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1) / 2)
  ∀ n : ℕ, 1000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 3 = 0 →
    Function.Injective (fun i : ℕ => F^[i] n) →
    (∀ k m B : ℕ, 0<k → 0 < m → B*3^(27*k) < m*2^(17*k) →
      ∃ i < m, 2^(27*k)*B ≤ F^[27*k*i] n) →
    ∃ k m B : ℕ, 0 < k ∧ 0 < m ∧ B * 3^(27*k) < m * 2^(17*k) ∧
      ∀ r < 2^(27*k), ((Finset.range m).filter
        (fun i => F^[27*k*i] n % 2^(27*k) = r)).card ≤ B

def H2 : Prop :=
  let F := (fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1) / 2)
  ∀ n : ℕ, 1000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 3 = 1 →
    Function.Injective (fun i : ℕ => F^[i] n) →
    (∀ k m B : ℕ, 0<k → 0 < m → B*3^(27*k) < m*2^(17*k) →
      ∃ i < m, 2^(27*k)*B ≤ F^[27*k*i] n) →
    ∃ k m B : ℕ, 0 < k ∧ 0 < m ∧ B * 3^(27*k) < m * 2^(17*k) ∧
      ∀ r < 2^(27*k), ((Finset.range m).filter
        (fun i => F^[27*k*i] n % 2^(27*k) = r)).card ≤ B

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3.H1 := by
  intro h1 h2 n hn hr h3 hinj
  let F := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
  change Function.Injective (fun i : ℕ=>F^[i] n) at hinj
  by_cases hfast : ∀ k m B : ℕ, 0<k → 0 < m → B*3^(27*k) < m*2^(17*k) →
    ∃ i < m, 2^(27*k)*B ≤ F^[27*k*i] n
  · by_cases hzero : n%3=0
    · exact h1 n hn hr hzero hinj hfast
    · exact h2 n hn hr (by omega) hinj hfast
  · push_neg at hfast
    obtain ⟨k,m,B,hk,hm,hbudget,hslow⟩ := hfast
    exact subcritical_witness F n k m B hk hm hbudget hinj hslow

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R3_H1_R1
