import OMAStatements.S_oeis_a351903
import Mathlib

/-! Divisor-block descent for A351903, using the original formalization. Earlier finite searches by @Orion258 motivated testing the weaker mutual occurrence condition. -/

namespace SymmetricDivisors
open OMA.S_oeis_a351903

private theorem mem_start {n d : ℕ} (h : d ∈ blockStarts n) : d ∈ n.divisors :=
  (Finset.mem_filter.mp h).1

private theorem start_one {n : ℕ} (hn : n ≠ 0) : 1 ∈ blockStarts n := by
  apply Finset.mem_filter.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩,?_⟩
  intro e he h
  exact False.elim (by have := Nat.pos_of_mem_divisors he; omega)

private theorem start_last {n : ℕ} (hn : n ≠ 0) (ho : ¬ 2 ∣ n) : n ∈ blockStarts n := by
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hn⟩,?_⟩
  intro e he hlt
  have ep := Nat.pos_of_mem_divisors he
  obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp he).1
  have ek : 2 < k := by
    have h0 : k ≠ 0 := by rintro rfl; simp_all
    have h1 : k ≠ 1 := by rintro rfl; simp_all
    have h2 : k ≠ 2 := by rintro rfl; exact ho ⟨e,by omega⟩
    omega
  rw [hk]
  nlinarith

private theorem first_sum {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) : blockSum n 1=1 := by
  let p := n.minFac
  have hp : 2 < p := by
    have h := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have h' : n.minFac ≠ 2 := fun he => ho ((Nat.minFac_eq_two_iff n).mp he)
    dsimp [p]; omega
  have start : p ∈ blockStarts n := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n,by omega⟩,?_⟩
    intro e he hl
    by_cases hu : 2 ≤ e
    · have hh := Nat.minFac_le_of_dvd hu (Nat.mem_divisors.mp he).1
      change e < n.minFac at hl
      omega
    · omega
  unfold blockSum
  have hf : n.divisors.filter (fun e => 1 ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (1 < f ∧ f ≤ e)) = {1} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨he,_,hh⟩
      by_contra h
      have pos := Nat.pos_of_mem_divisors he
      exact hh p start ⟨by omega,Nat.minFac_le_of_dvd (by omega) (Nat.mem_divisors.mp he).1⟩
    · rintro rfl
      exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,le_rfl,by intro f _; omega⟩
  rw [hf]; simp

private theorem last_sum {n : ℕ} (hn : 0<n) : blockSum n n = n := by
  unfold blockSum
  have hf : n.divisors.filter (fun e => n ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (n < f ∧ f ≤ e)) = {n} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨he,h,_⟩ => le_antisymm (Nat.le_of_dvd hn (Nat.mem_divisors.mp he).1) h,
      by rintro rfl; exact ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩,le_rfl,by intro f _; omega⟩⟩
  rw [hf]; simp

set_option maxHeartbeats 800000 in
theorem odd_outer_value {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) : part n 0 = (n+1)/2 := by
  have h1 := start_one (by omega : n ≠ 0)
  have hN := start_last (by omega : n ≠ 0) ho
  let s := blockStarts n
  have ne : s.Nonempty := ⟨1,h1⟩
  have p : 0 < s.card := Finset.card_pos.mpr ne
  have len : s.sort.length = s.card := s.length_sort _
  have mn : s.min' ne = 1 := le_antisymm (s.min'_le _ h1)
    (Nat.pos_of_mem_divisors (mem_start (s.min'_mem ne)))
  have mx : s.max' ne = n := le_antisymm
    (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (mem_start (s.max'_mem ne))).1) (s.le_max' _ hN)
  have left : s.sort.getD 0 0 = 1 := by
    have hh : 0 < s.sort.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    exact (Finset.sorted_zero_eq_min'_aux s hh ne).trans mn
  have right : s.sort.getD (s.card-1) 0 = n := by
    rw [← len]
    have hh : s.sort.length-1 < s.sort.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    exact (Finset.sorted_last_eq_max'_aux s hh ne).trans mx
  have left' : (blockList n).getD 0 0 = 1 := left
  have right' : (blockList n).getD (numBlocks n-1) 0 = n := right
  simp only [part,blockSumAt,Nat.sub_zero,left',right',first_sum hn ho,last_sum (by omega : 0<n)]
  rw [Nat.add_comm]

theorem odd_outer {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) : hasPart n ((n+1)/2) :=
  ⟨0,Finset.card_pos.mpr ⟨1,start_one (by omega)⟩,odd_outer_value hn ho⟩

/-- A least source for a part of size x is at most 2*x-1. -/
theorem least_bound {x y : ℕ} (hx : 1 ≤ x) (h : IsLeast {n : ℕ | hasPart n x} y) :
    y < 2*x := by
  by_cases one : x = 1
  · subst x
    have hp : hasPart 1 1 := ⟨0,by decide +kernel,by decide +kernel⟩
    have := h.2 hp
    omega
  have hp := odd_outer (n := 2*x-1) (by omega) (by omega)
  have eq : (2*x-1+1)/2=x := by omega
  rw [eq] at hp
  have := h.2 hp
  omega


private theorem starts_power_two (k : ℕ) : blockStarts (2^k) = {1} := by
  ext d
  rw [Finset.mem_singleton]
  constructor
  · intro hd
    obtain ⟨hd,hbefore⟩ := Finset.mem_filter.mp hd
    obtain ⟨j,hj,rfl⟩ := (Nat.mem_divisors_prime_pow Nat.prime_two k).mp hd
    cases j with
    | zero => rfl
    | succ j =>
      have prev : 2^j ∈ (2^k).divisors :=
        (Nat.mem_divisors_prime_pow Nat.prime_two k).mpr ⟨j,by omega,rfl⟩
      have pos : 0 < (2:ℕ)^j := pow_pos (by decide) _
      have bound := hbefore (2^j) prev (by rw [pow_succ]; omega)
      rw [pow_succ] at bound
      omega
  · rintro rfl
    exact start_one (by positivity)

/-- A two-cycle involving a power of two can only have its proposed mate. -/
theorem part_power_two {y k : ℕ} (h : hasPart (2^k) y) : y=2^(k+1)-1 := by
  classical
  obtain ⟨i,hi,eq⟩ := h
  have ss := starts_power_two k
  have count : numBlocks (2^k) = 1 := by simp [numBlocks,ss]
  have list : blockList (2^k) = [1] := by simp [blockList,ss]
  have iz : i=0 := by omega
  subst i
  have val : blockSum (2^k) 1 = 2^(k+1)-1 := by
    unfold blockSum
    calc
      _ = ∑ e ∈ (2^k).divisors, e := by
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨And.left,fun h => ⟨h,Nat.pos_of_mem_divisors h,by simp [ss]⟩⟩
      _ = _ := by
        rw [Nat.sum_divisors_prime_pow Nat.prime_two]
        have g := geom_sum_mul_add (1:ℕ) (k+1)
        simp at g
        omega
  simp [part,count,blockSumAt,list,val] at eq
  omega

end SymmetricDivisors

namespace SymmetricDivisors
open OMA.S_oeis_a351903

private theorem one_start {n : ℕ} (hn : n ≠ 0) (hc : numBlocks n = 1) :
    blockStarts n = {1} := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  have h := start_one hn
  rw [ha, Finset.mem_singleton] at h
  simpa [← h] using ha

theorem one_block_value {n y : ℕ} (hn : n ≠ 0) (hc : numBlocks n = 1) (hp : hasPart n y) :
    y = ∑ d ∈ n.divisors, d := by
  obtain ⟨i,hi,eq⟩ := hp
  have ss := one_start hn hc
  have list : blockList n = [1] := by simp [blockList,ss]
  have iz : i=0 := by omega
  subst i
  have val : blockSum n 1 = ∑ e ∈ n.divisors, e := by
    unfold blockSum
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.left,fun h => ⟨h,Nat.pos_of_mem_divisors h,by simp [ss]⟩⟩
  simp [part,hc,blockSumAt,list,val] at eq
  omega

private theorem pair_sigma {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hlt : d < n) :
    d+n ≤ ∑ e ∈ n.divisors, e := by
  have sub : ({d,n} : Finset ℕ) ⊆ n.divisors := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hd,hn⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl,hn⟩
  simpa only [Finset.sum_pair hlt.ne] using Finset.sum_le_sum_of_subset (f:=fun e : ℕ => e) sub

/-- A positive one-block integer that is not a power of two is nondeficient. -/
theorem dense_sigma {n : ℕ} (hn : n ≠ 0) (hc : numBlocks n = 1)
    (hpow : ∀ k : ℕ, n ≠ 2^k) : 2*n ≤ ∑ e ∈ n.divisors,e := by
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm : m ≠ 1 := by intro h; exact hpow k (by simp [h])
  have mp : 0 < m := by by_contra! h; simp_all
  have pr := Nat.minFac_prime hm
  let p := m.minFac
  let c : ℕ := 2^k
  have pc : 0<c := pow_pos (by decide) _
  have dp : p ∣ m := Nat.minFac_dvd m
  have p2 : 2 ≤ p := pr.two_le
  have bound : p ≤ 2*c := by
    by_contra! large
    have hs : p ∈ blockStarts (c*m) := by
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right dp c, hn⟩,?_⟩
      intro e he hlt
      have ep := Nat.pos_of_mem_divisors he
      have cp := (Nat.coprime_of_lt_minFac ep.ne' hlt).symm
      have le := Nat.le_of_dvd pc (cp.dvd_of_dvd_mul_right (Nat.mem_divisors.mp he).1)
      omega
    rw [one_start hn hc, Finset.mem_singleton] at hs
    omega
  have po : Odd p := odd.of_dvd_nat dp
  obtain ⟨z,hz⟩ := po
  have bp : p ≤ 2*c-1 := by omega
  have cop : c.Coprime m := odd.coprime_two_left.pow_left k
  change 2*(c*m) ≤ _
  rw [cop.sum_divisors_mul]
  have sc : ∑ d ∈ c.divisors,d = 2*c-1 := by
    dsimp [c]
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have g := geom_sum_mul_add (1:ℕ) (k+1)
    simp [pow_succ] at g
    omega
  rw [sc]
  obtain ⟨t,ht⟩ := dp
  have tp : 0<t := by by_contra! h; simp_all
  have small : t < m := by nlinarith
  have low := pair_sigma mp.ne' (Dvd.intro_left p ht.symm) small
  have mul := Nat.mul_le_mul_left (2*c-1) low
  have extra := Nat.mul_le_mul_right t bp
  have cc : (2*c-1)+1=2*c := by omega
  calc
    2*(c*m) = ((2*c-1)+1)*m := by rw [cc]; ring
    _ ≤ (2*c-1)*(t+m) := by rw [add_mul,one_mul,mul_add]; nlinarith only [extra,ht]
    _ ≤ _ := mul

end SymmetricDivisors

namespace SymmetricDivisors
open OMA.S_oeis_a351903

private def group (n d : ℕ) : Finset ℕ :=
  n.divisors.filter (fun e => d ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (d < f ∧ f ≤ e))

private theorem group_sub (n d : ℕ) : group n d ⊆ n.divisors := Finset.filter_subset _ _

private theorem groups_disjoint {n a b : ℕ} (ha : a ∈ blockStarts n) (hb : b ∈ blockStarts n)
    (hne : a ≠ b) : Disjoint (group n a) (group n b) := by
  apply Finset.disjoint_left.mpr
  intro e h1 h2
  obtain ⟨_,h1a,h1b⟩ := Finset.mem_filter.mp h1
  obtain ⟨_,h2a,h2b⟩ := Finset.mem_filter.mp h2
  rcases lt_or_gt_of_ne hne with h | h
  · exact h1b b hb ⟨h,h2a⟩
  · exact h2b a ha ⟨h,h1a⟩

private theorem start_at {n i : ℕ} (hi : i < numBlocks n) :
    (blockList n).getD i 0 ∈ blockStarts n := by
  have len : (blockList n).length = numBlocks n := (blockStarts n).length_sort _
  have bound : i < (blockList n).length := by omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  exact (Finset.mem_sort _).mp (List.getElem_mem bound)

private theorem start_increases {n i j : ℕ} (hij : i < j) (hj : j < numBlocks n) :
    (blockList n).getD i 0 < (blockList n).getD j 0 := by
  have len : (blockList n).length = numBlocks n := (blockStarts n).length_sort _
  have hi' : i < (blockList n).length := by omega
  have hj' : j < (blockList n).length := by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
  exact ((blockStarts n).sortedLT_sort.pairwise).rel_get_of_lt
    (a:=⟨i,hi'⟩) (b:=⟨j,hj'⟩) hij

theorem sparse_sigma {n y : ℕ} (hn : 0 < n) (hcount : 2 ≤ numBlocks n)
    (hpart : hasPart n y) (hy : n ≤ y) : 2*n ≤ ∑ e ∈ n.divisors,e := by
  obtain ⟨i,hi,eq⟩ := hpart
  let j := numBlocks n-1-i
  have hj : j < numBlocks n := by dsimp [j]; omega
  let a := (blockList n).getD i 0
  let b := (blockList n).getD j 0
  have eq' : (blockSum n a + blockSum n b)/2=y := eq
  have sa : blockSum n a = ∑ e ∈ group n a,e := rfl
  have sb : blockSum n b = ∑ e ∈ group n b,e := rfl
  by_cases same : a=b
  · have ieq : i=j := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with h | h
      · exact (start_increases h hj).ne same
      · exact (start_increases h hi).ne same.symm
    have next : i+1 < numBlocks n := by dsimp [j] at ieq; omega
    let d := (blockList n).getD (i+1) 0
    have sd : d ∈ blockStarts n := start_at next
    have ad : a < d := start_increases (Nat.lt_succ_self _) next
    have dn := Nat.le_of_dvd hn (Nat.mem_divisors.mp (mem_start sd)).1
    have missing : n ∉ group n a := by
      intro inc
      exact (Finset.mem_filter.mp inc).2.2 d sd ⟨ad,dn⟩
    have sub : insert n (group n a) ⊆ n.divisors := by
      apply Finset.insert_subset
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩
      · exact group_sub _ _
    have les := Finset.sum_le_sum_of_subset (f:=fun e : ℕ => e) sub
    rw [Finset.sum_insert missing, ← sa] at les
    rw [← same] at eq'
    omega
  · have dis := groups_disjoint (start_at hi) (start_at hj) same
    have sub : group n a ∪ group n b ⊆ n.divisors :=
      Finset.union_subset (group_sub _ _) (group_sub _ _)
    have les := Finset.sum_le_sum_of_subset (f:=fun e : ℕ => e) sub
    rw [Finset.sum_union dis, ← sa, ← sb] at les
    omega
end SymmetricDivisors

namespace SymmetricDivisors
open OMA.S_oeis_a351903

private theorem left_part {n v : ℕ} (hp : hasPart n v) :
    ∃ i, i < numBlocks n ∧ i ≤ numBlocks n-1-i ∧ part n i=v := by
  obtain ⟨i,hi,eq⟩ := hp
  by_cases le : i ≤ numBlocks n-1-i
  · exact ⟨i,hi,le,eq⟩
  let j := numBlocks n-1-i
  have rev : numBlocks n-1-j=i := by dsimp [j]; omega
  refine ⟨j,by dsimp [j]; omega,by rw [rev]; dsimp [j]; omega,?_⟩
  unfold part at eq ⊢
  rw [rev,Nat.add_comm]
  exact eq

end SymmetricDivisors

namespace OMA.R_oeis_a351903_R1
open OMA.S_oeis_a351903 SymmetricDivisors

/-- Ordered candidate pairs surviving divisor-sum, block and least-source bounds. -/
private def candidate (x y : ℕ) : Prop :=
  1 < x ∧ x ≤ y ∧ y < 2*x ∧ 2 ≤ numBlocks x ∧ 2 ≤ numBlocks y ∧
    2*x ≤ ∑ d ∈ x.divisors,d

/-- An earlier occurrence destroys the proposed mutual minimality. -/
private def earlier (x y : ℕ) : Prop :=
  (∃ t < y, hasPart t x) ∨ (∃ t < x, hasPart t y)

/-- Descent for mutual outer parts. The smaller source is even, and an odd
larger source forces the extreme value y=2x-1. -/
def H1 : Prop := ∀ x y, candidate x y → 2 ∣ x → (¬ 2 ∣ y → y=2*x-1) →
  part x 0=y → part y 0=x → earlier x y

/-- Descent when at least one occurrence is interior. Only the first half
of either palindromic row is needed. -/
def H2 : Prop := ∀ x y, candidate x y → ∀ i j,
  i < numBlocks x → i ≤ numBlocks x-1-i →
  j < numBlocks y → j ≤ numBlocks y-1-j →
  0 < i+j → part x i=y → part y j=x → earlier x y

theorem ordered (h1 : H1) (h2 : H2) {x y : ℕ} (hx : 1 ≤ x) (xy : x ≤ y)
    (hyx : IsLeast {n : ℕ | hasPart n x} y) (hxy : IsLeast {n : ℕ | hasPart n y} x) :
    ∃ k : ℕ, x=2^k ∧ y=2^(k+1)-1 := by
  by_cases pow : ∃ k : ℕ, x=2^k
  · obtain ⟨k,rfl⟩ := pow
    exact ⟨k,rfl,part_power_two hxy.1⟩
  push Not at pow
  have xbig : 1 < x := by have := pow 0; simp at this; omega
  have bound := least_bound hx hyx
  have sx : 2 ≤ numBlocks x := by
    have pos : 0 < numBlocks x := by obtain ⟨i,hi,_⟩ := hxy.1; omega
    by_contra! small
    have one : numBlocks x = 1 := by omega
    have eq := one_block_value (by omega : x ≠ 0) one hxy.1
    have large := dense_sigma (by omega : x ≠ 0) one pow
    omega
  have sy : 2 ≤ numBlocks y := by
    have pos : 0 < numBlocks y := by obtain ⟨i,hi,_⟩ := hyx.1; omega
    by_contra! small
    have one : numBlocks y = 1 := by omega
    have eq := one_block_value (by omega : y ≠ 0) one hyx.1
    have large := pair_sigma (by omega : y ≠ 0) (one_dvd y) (by omega)
    omega
  have hc : candidate x y := ⟨xbig,xy,bound,sx,sy,sparse_sigma hx sx hxy.1 xy⟩
  obtain ⟨i,hi,il,ie⟩ := left_part hxy.1
  obtain ⟨j,hj,jl,je⟩ := left_part hyx.1
  have descent : earlier x y := by
    by_cases first : i+j=0
    · have iz : i=0 := by omega
      have jz : j=0 := by omega
      subst i; subst j
      apply h1 x y hc _ _ ie je
      · by_contra odd
        have v := odd_outer_value xbig odd
        omega
      · intro odd
        have v := odd_outer_value (by omega : 1 < y) odd
        change ¬ 2 ∣ y at odd
        omega
    · exact h2 x y hc i j hi il hj jl (by omega) ie je
  rcases descent with ⟨t,ht,hp⟩ | ⟨t,ht,hp⟩
  · exact False.elim ((Nat.not_le_of_lt ht) (hyx.2 hp))
  · exact False.elim ((Nat.not_le_of_lt ht) (hxy.2 hp))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351903.main := by
  intro h1 h2 x y hx hy hyx hxy
  rcases le_total x y with h | h
  · obtain ⟨k,hk⟩ := ordered h1 h2 hx h hyx hxy
    exact ⟨k,Or.inl hk⟩
  · obtain ⟨k,hk⟩ := ordered h1 h2 hy h hxy hyx
    exact ⟨k,Or.inr hk⟩
end OMA.R_oeis_a351903_R1
