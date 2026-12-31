import OMAStatements.S_mo_385747

namespace OMA.R_mo_385747_R3
open Classical

/- 加权区间估计。s 与 T 分别由数位和及前缀和的递推式唯一确定。
   P 的归纳条件给出从 (i,x) 到 (j,y) 的有限路径。 -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, s 0 = 0 → (∀ a, s a = s (a / 10) + a % 10) →
  ∀ T : (ℕ → ℕ) → ℕ → ℕ, (∀ g, T g 0 = 0) → (∀ g n, T g (n+1) = T g n + g n) →
  ∀ c h M N i j x y : ℕ,
  c ≤ 5 → N ≤ 10^h → x < 10000*M → j ≤ 10^h → 10000*N ≤ y →
  let ph := fun t v : ℕ => (t+1+0+8*(v+c)) % 9
  ph i x % 3 ≠ 0 →
  (∀ P : ℕ → ℕ → Prop, P i x →
    (∀ t v w, P t v → w+s t+0 ≤ v+s v+c → ph (t+1) w = 2*ph t v % 9 → P (t+1) w) →
    P j y) →
  let wt := fun a => 7^(s a) * 8^(9*h-s a)
  let mass := fun a => @ite ℕ (∀ z < 10000*a, z+s z ≤ 10000*a+s a+72) (Classical.propDecidable _) (wt a) 0
  2108000 * 8^(5-c) * (T mass N - T mass M) ≤ 10004 * 7^(5-c) * (T wt j - T wt i)

/- 用区间估计证明每条十进制轨道都与其模 9 分类的代表相遇。 -/
def H2 : Prop :=
  (∀ s : ℕ → ℕ, s 0 = 0 → (∀ a, s a = s (a / 10) + a % 10) →
  ∀ T : (ℕ → ℕ) → ℕ → ℕ, (∀ g, T g 0 = 0) → (∀ g n, T g (n+1) = T g n + g n) →
  ∀ c h M N i j x y : ℕ,
  c ≤ 5 → N ≤ 10^h → x < 10000*M → j ≤ 10^h → 10000*N ≤ y →
  let ph := fun t v : ℕ => (t+1+0+8*(v+c)) % 9
  ph i x % 3 ≠ 0 →
  (∀ P : ℕ → ℕ → Prop, P i x →
    (∀ t v w, P t v → w+s t+0 ≤ v+s v+c → ph (t+1) w = 2*ph t v % 9 → P (t+1) w) →
    P j y) →
  let wt := fun a => 7^(s a) * 8^(9*h-s a)
  let mass := fun a => @ite ℕ (∀ z < 10000*a, z+s z ≤ 10000*a+s a+72) (Classical.propDecidable _) (wt a) 0
  2108000 * 8^(5-c) * (T mass N - T mass M) ≤ 10004 * 7^(5-c) * (T wt j - T wt i)) →
  ∀ k : ℕ, 0 < k → ∃ i j : ℕ,
    OMA.S_mo_385747.f^[i] k = OMA.S_mo_385747.f^[j] (Nat.gcd k 9)

theorem main : H1 → H2 → type_of% @OMA.S_mo_385747.main := by
  intro bound classify k hk
  refine ⟨Nat.gcd k 9, ?_, classify bound k hk⟩
  have h : ∀ z : Fin 9, Nat.gcd 9 z.val ∈ ({1, 3, 9} : Finset ℕ) := by decide
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  exact h ⟨k % 9, Nat.mod_lt _ (by decide)⟩

end OMA.R_mo_385747_R3
