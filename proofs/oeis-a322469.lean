import OMAStatements.S_oeis_a322469
import Mathlib


namespace Fischer
open OMA.S_oeis_a322469

private def chain : ℕ → ℕ → List ℕ
  | 0,u => [u]
  | v+1,u => 3^(v+1)*u :: 3^v*u :: chain v (2*u)

private lemma run_chain (v u : ℕ) (hu : ¬3 ∣ u) : run (3^v*u)=chain v u := by
  induction v generalizing u with
  | zero => simp only [pow_zero,one_mul,chain]; rw [run]; simp [hu]
  | succ v ih =>
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; exact hu (dvd_zero _))
    have h3 : 3^(v+1)*u = 3*(3^v*u) := by ring
    have hdiv : 3^(v+1)*u/3=3^v*u := by rw [h3]; omega
    rw [run, if_pos ⟨by positivity, h3 ▸ dvd_mul_right _ _⟩, hdiv, chain]
    congr 2
    rw [show 2*(3^v*u)=3^v*(2*u) by ring]
    exact ih _ (by omega)

@[simp] private lemma chain_len (v u : ℕ) : (chain v u).length=2*v+1 := by
  induction v generalizing u with
  | zero => simp [chain]
  | succ v ih => simp [chain,ih]; omega

private lemma chain_end (v u : ℕ) :
    (chain (v+1) u)[2*v+1]? = some (2^v*u) := by
  induction v generalizing u with
  | zero => simp [chain]
  | succ v ih =>
    rw [show 2*(v+1)+1=(2*v+1)+2 by omega]
    change (chain (v+1) (2*u))[2*v+1]? = _
    rw [ih,pow_succ]; ring_nf

private lemma chain_min (v u b : ℕ) (hb : b ∈ chain (v+1) u) : 2^v*u ≤ b := by
  induction v generalizing u b with
  | zero => simp [chain] at hb; rcases hb with rfl | rfl | rfl <;> simp <;> omega
  | succ v ih =>
    rw [chain] at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _)
        (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
    · simpa only [pow_succ,Nat.mul_assoc] using ih _ _ hb

private lemma later_min (i k t : ℕ) (hi : 3^(2*k+1) ≤ 4*i+3) (ht : t ∈ row i) :
    4^k ≤ t := by
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : 4*i+3≠0) 3 (by decide)
  change t ∈ run (4*i+3) at ht
  rw [he,run_chain _ _ hu] at ht
  rw [he] at hi
  have h4 : 4^k=2^(2*k) := by rw [pow_mul]; norm_num
  rw [h4]
  cases v with
  | zero =>
    simp [chain] at ht
    subst t
    simpa only [pow_zero,one_mul] using
      (le_trans (le_trans (Nat.pow_le_pow_left (by decide : 2≤3) (2*k))
        (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2*k≤2*k+1))) hi)
  | succ v =>
    refine le_trans ?_ (chain_min v u _ ht)
    have hu0 : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; exact hu (dvd_zero _))
    by_cases hv : 2*k ≤ v
    · exact le_trans (Nat.pow_le_pow_right (by decide : 0<2) hv) (by simpa using Nat.mul_le_mul_left (2^v) hu0)
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : v ≤ 2*k)
      have ha : 3^(v+1)*3^r ≤ 3^(v+1)*u := by
        simpa only [←pow_add,show v+1+r=2*k+1 by omega] using hi
      have hb := Nat.le_of_mul_le_mul_left ha (by positivity)
      rw [hr,pow_add]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 2≤3) r).trans hb)

private abbrev L (i : ℕ) := (row i).length
private abbrev S (i : ℕ) := (rows i).length

private lemma rowlen (i : ℕ) : 0 < L i := by
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : 4*i+3≠0) 3 (by decide)
  simp only [L,row,he,run_chain _ _ hu,chain_len]
  omega

private lemma single (i : ℕ) (h : ¬3 ∣ (4*i+3)) : L i=1 := by
  change (run (4*i+3)).length=1
  rw [run,if_neg (fun hd => h hd.2)]
  rfl

private lemma triple (i u : ℕ) (h : 4*i+3=3*u) (hu : ¬3 ∣ u) : L i=3 := by
  change (run (4*i+3)).length=3
  rw [h, ←show 3^1=3 by decide,run_chain _ _ hu,chain_len]
  decide

private lemma nine (i : ℕ) : L (9*i+6)=4+L i := by
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : 4*i+3≠0) 3 (by decide)
  have h : 4*(9*i+6)+3=3^(v+2)*u := by
    calc
      _ = 9*(4*i+3) := by ring
      _ = _ := by rw [he,pow_add]; ring
  simp only [L,row,h,he,run_chain _ _ hu,chain_len]
  omega

private def R : ℕ → ℕ
  | 0 => 0
  | k+1 => 9*R k+6

private lemma record_start (k : ℕ) : 4*R k+3=3^(2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 4*(9*R k+6)+3=_
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add, ←ih]
    ring


private lemma step (i : ℕ) : S (i+1) = S i+L i := List.length_append

-- Count one period of nine starting indices. Only the seventh row recurses.
private lemma record_prefix (k : ℕ) : S (R k)+2*k=2*R k := by
  have six (i : ℕ) : S (9*i+6)=S (9*i)+10 := by
    have t := triple (9*i) (12*i+1) (by omega) (by omega)
    have u := triple (9*i+3) (12*i+5) (by omega) (by omega)
    rw [step (9*i+5),step (9*i+4),step (9*i+3),step (9*i+2),step (9*i+1),step (9*i)]
    simp (disch:=omega) only [single,t,u]
  have block (i : ℕ) : S (9*i)=S i+16*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,step (9*i+8),step (9*i+7),step (9*i+6),six,step i,nine]
      simp (disch:=omega) only [single]
      omega
  induction k with
  | zero => rfl
  | succ k ih => rw [R,six,block];omega

private lemma position (k : ℕ) : pos k = S (R k) + (4*k+2) := by
  unfold pos
  rw [←record_start]
  have := record_prefix k
  omega

private lemma record_end (k : ℕ) : (row (R k))[4*k+1]? = some (4^k) := by
  unfold row
  rw [record_start]
  have h := run_chain (2*k+1) 1 (by decide)
  simp only [Nat.mul_one] at h
  rw [h,show 4*k+1=2*(2*k)+1 by omega,chain_end]
  simp [pow_mul]

private lemma grow : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step]
  exact Nat.lt_add_of_pos_right (rowlen i)

private lemma get_persist (m n t : ℕ) (hmn : m ≤ n) (ht : t < S m) :
    (rows n)[t]?=(rows m)[t]? := by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    change (rows n ++ row n)[t]?=_
    rw [List.getElem?_append_left (ht.trans_le (grow.monotone h)),ih]

private lemma special (k : ℕ) : a (pos k) = 4^k := by
  let r := R k
  have hpos : pos k=S r+(4*k+2) := position k
  have hidx : pos k-1=S r+(4*k+1) := by omega
  have hend := record_end k
  have hlt : 4*k+1 < L r := by
    by_contra! h
    rw [List.getElem?_eq_none (by exact h)] at hend
    contradiction
  have hle : r+1 ≤ pos k := by have : r ≤ S r := grow.id_le r; omega
  have ht : pos k-1 < S (r+1) := by
    change _ < (rows r ++ row r).length
    simp only [List.length_append]; dsimp only [S,L] at hidx hlt; omega
  unfold a
  rw [get_persist (r+1) (pos k) _ hle ht]
  change ((rows r ++ row r)[pos k-1]?).getD 0=_
  rw [List.getElem?_append_right (by change S r ≤ _; omega),
    show pos k-1-(rows r).length=4*k+1 by change pos k-1-S r=4*k+1; omega]
  exact congrArg (fun o : Option ℕ => o.getD 0) hend

private lemma suffix_row (k n t : ℕ) (ht : S (R k) ≤ t) (hn : t<S n) :
    4^k ≤ ((rows n)[t]?).getD 0 := by
  induction n with
  | zero => simp [S,rows] at hn
  | succ n ih =>
    change 4^k ≤ ((rows n ++ row n)[t]?).getD 0
    by_cases htn : t<S n
    · rw [List.getElem?_append_left htn]
      exact ih htn
    · have hri : R k ≤ n := by
        by_contra! hri
        have hmon := grow.monotone (show n+1 ≤ R k from hri)
        omega
      have hrlen : t - S n < L n := by
        change t < (rows n ++ row n).length at hn
        rw [List.length_append] at hn
        dsimp only [S,L] at *; omega
      rw [List.getElem?_append_right (by exact Nat.le_of_not_gt htn),
        List.getElem?_eq_getElem hrlen]
      apply later_min n k _ (by rw [←record_start]; omega)
      apply List.getElem_mem

private lemma suffix (k j : ℕ) (hj : pos k ≤ j) : 4^k ≤ a j := by
  have h := position k
  have hge : j ≤ S j := grow.id_le j
  apply suffix_row k j (j-1) (by omega) (by omega)

theorem result : ∀ k : ℕ, a (pos k)=4^k ∧
    (∀ j : ℕ, pos k ≤ j → j < pos (k+1) → a (pos k) ≤ a j) ∧
    (∀ j : ℕ, pos k ≤ j → 4^k ≤ a j) := by
  intro k
  refine ⟨special k, ?_, suffix k⟩
  intro j hj _
  rw [special]
  exact suffix k j hj

end Fischer

theorem OMA.solution : type_of% @OMA.S_oeis_a322469.main := Fischer.result
