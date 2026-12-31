import OMAReductions.R_oeis_a389335_R2

/- 把 14 至 48 的偶数阶所需的有限算术证书与图论推导分开。test 逐项检查从 0 到给定上界的所有行。 -/
namespace OMA.R_oeis_a389335_R2_H1_R1

def H1 : Prop :=
  ∀ test : (ℕ → Bool) → ℕ → Bool,
  (∀ f, test f 0 = f 0) → (∀ f i, test f (i+1) = (f (i+1) && test f i)) →
  let pairs (m : ℕ) := m*(m-1)/2
  let lookup (code i : Nat) := (code >>> (14*i)) % 16384
  let toll (l m t b j : Nat) :=
    l*m + t*(b-1-t) + t*max t (m-(if b=1 then 0 else 1)-j-t)
  let raw (l m b j : Nat) :=
    m + (min (l/2) (l+1-b) - 1)*j + (b-1)
  let profile (l m t k : Nat) :=
    test (fun b => if b = 1 ∨ l/2 < b then
      test (fun j => decide (m < (if b=1 then 0 else 1)+j ∨
        raw l m b j ≤ k ∨ toll l m t b j < (t+1)*(k+1))) m else true) l
  let coarse (l m t : Nat) :=
    l*m + t*(l-1-t) + t*max t (m-t)
  let opt (code aux M l : Nat) :=
    let m := M-l
    let entry := lookup aux (M*8+l/2-3)
    let t := max (l/2-1) (lookup code m / m) + entry%2
    let k := if aux=0 then coarse l m t / (t+1) else entry/2
    decide (l/2 ≤ t+1) &&
    (decide (coarse l m t < (t+1)*(k+1)) || profile l m t k) &&
    decide (pairs l + lookup code (m-1) + l + m - 1 ≤ lookup code M) &&
    test (fun u => decide (pairs l + lookup code u + 2*m - u ≤ lookup code M ∧
      pairs l - (l-4) + lookup code u + t*(m-u) + k ≤ lookup code M)) m
  let row (n code aux M : Nat) :=
    let e := lookup code M + 1
    decide (pairs M ≤ lookup code M) ||
      (decide (4*M*e + 2*(M-1)*M*M < 4*e*e) &&
        test (fun h => if 3 ≤ h ∧ 2*h ≤ M ∧ 2*h+2 ≤ n then opt code aux M (2*h)
          else true) (n/2))
  ∀ n : ℕ, 14 ≤ n → n ≤ 48 → n%2=0 →
    ∃ N code aux, n ≤ N ∧ test (row N code aux) (4*N-3) = true ∧
      3 * lookup code (4*n-3) < pairs (4*n-3)

def H2 : Prop :=
  (∀ test : (ℕ → Bool) → ℕ → Bool,
  (∀ f, test f 0 = f 0) → (∀ f i, test f (i+1) = (f (i+1) && test f i)) →
  let pairs (m : ℕ) := m*(m-1)/2
  let lookup (code i : Nat) := (code >>> (14*i)) % 16384
  let toll (l m t b j : Nat) :=
    l*m + t*(b-1-t) + t*max t (m-(if b=1 then 0 else 1)-j-t)
  let raw (l m b j : Nat) :=
    m + (min (l/2) (l+1-b) - 1)*j + (b-1)
  let profile (l m t k : Nat) :=
    test (fun b => if b = 1 ∨ l/2 < b then
      test (fun j => decide (m < (if b=1 then 0 else 1)+j ∨
        raw l m b j ≤ k ∨ toll l m t b j < (t+1)*(k+1))) m else true) l
  let coarse (l m t : Nat) :=
    l*m + t*(l-1-t) + t*max t (m-t)
  let opt (code aux M l : Nat) :=
    let m := M-l
    let entry := lookup aux (M*8+l/2-3)
    let t := max (l/2-1) (lookup code m / m) + entry%2
    let k := if aux=0 then coarse l m t / (t+1) else entry/2
    decide (l/2 ≤ t+1) &&
    (decide (coarse l m t < (t+1)*(k+1)) || profile l m t k) &&
    decide (pairs l + lookup code (m-1) + l + m - 1 ≤ lookup code M) &&
    test (fun u => decide (pairs l + lookup code u + 2*m - u ≤ lookup code M ∧
      pairs l - (l-4) + lookup code u + t*(m-u) + k ≤ lookup code M)) m
  let row (n code aux M : Nat) :=
    let e := lookup code M + 1
    decide (pairs M ≤ lookup code M) ||
      (decide (4*M*e + 2*(M-1)*M*M < 4*e*e) &&
        test (fun h => if 3 ≤ h ∧ 2*h ≤ M ∧ 2*h+2 ≤ n then opt code aux M (2*h)
          else true) (n/2))
  ∀ n : ℕ, 14 ≤ n → n ≤ 48 → n%2=0 →
    ∃ N code aux, n ≤ N ∧ test (row N code aux) (4*N-3) = true ∧
      3 * lookup code (4*n-3) < pairs (4*n-3)) →
  ∀ n : ℕ, 4 ≤ n → n % 2 = 0 →
  ∀ c : Fin (4 * n - 3) → Fin (4 * n - 3) → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin n → Fin (4 * n - 3)) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

theorem main : H1 → H2 → OMA.R_oeis_a389335_R2.H1 := by
  intro rows graph
  exact graph rows

end OMA.R_oeis_a389335_R2_H1_R1
