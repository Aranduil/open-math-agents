import OMAReductions.R_tag_system_11111_20_1_R1
import Mathlib

/-!
# Valuation runs in the 11111_20_1 system

A reduction of @damred's second terminal family. Starting at 7, strip
all powers of two after each odd update. Record only their exponents.
A candidate with k+1 odd steps has total exponent N in a logarithmic
window. Inside it, a short run of threes detects arrival at one.

Source: https://wiki.bbchallenge.org/wiki/Post_Tag_System
-/

namespace OMA.R_tag_system_11111_20_1_R1_H2_R1

/-- The low window contains at most one possible total exponent for each k. -/
def H1 : Prop :=
  let U := fun i : ℕ => (fun x : ℕ => (5*x+3).divMaxPow 2)^[i] 7
  let G := fun i => padicValNat 2 (5*U i+3)
  ∀ k : ℕ, let P := 2^((List.range (k+1)).map G).sum
           let B := 7*5^(k+1)
           ((List.range (k+1)).map U).Nodup → G k % 20 = 15 →
           B < P → P < 2*B → ∃ j ≤ Nat.log 512 (k+2), G (k+1+j) ≠ 3

/-- Higher total exponents have a shorter run test. -/
def H2 : Prop :=
  let U := fun i : ℕ => (fun x : ℕ => (5*x+3).divMaxPow 2)^[i] 7
  let G := fun i => padicValNat 2 (5*U i+3)
  ∀ k : ℕ, let P := 2^((List.range (k+1)).map G).sum
           let B := 7*5^(k+1)
           ((List.range (k+1)).map U).Nodup → G k % 20 = 15 →
           2*B ≤ P → P^3 ≤ (k+2)*B^3 →
           ∃ j ≤ Nat.log 512 ((k+2)/8), G (k+1+j) ≠ 3

section

/-- At rank i among distinct odd inputs greater than one, u ≥ 2i+3. -/
lemma rank_bound (u i : ℕ) (hu : 2*i+3 ≤ u) :
    (i+1)*(5*u+3)^3 ≤ (i+2)*(5*u)^3 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hu
  ring_nf
  omega

lemma sorted_bound (L : List ℕ) (i : ℕ) (hs : L.Pairwise (· < ·))
    (h : ∀ x ∈ L, 2*i+3 ≤ x ∧ x%2 = 1) :
    (i+1)*(L.map (fun x => 5*x+3)).prod^3 ≤
      (i+L.length+1)*(5^L.length*L.prod)^3 := by
  induction L generalizing i with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ho⟩ := h a (by simp)
    obtain ⟨lt,hs'⟩ := List.pairwise_cons.mp hs
    have tail := ih (i+1) hs' (by
      intro x hx
      have := h x (List.mem_cons_of_mem _ hx)
      have := lt x hx
      omega)
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ 5]
    calc
      _ = ((i+1)*(5*a+3)^3)*(l.map (fun x => 5*x+3)).prod^3 := by ring
      _ ≤ ((i+2)*(5*a)^3)*(l.map (fun x => 5*x+3)).prod^3 :=
        Nat.mul_le_mul_right _ (rank_bound _ _ ha)
      _ = (5*a)^3*((i+1+1)*(l.map (fun x => 5*x+3)).prod^3) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left ((5*a)^3) tail).trans (by apply le_of_eq; ring)

lemma product_bound (L : List ℕ) (hn : L.Nodup)
    (h : ∀ x ∈ L, 3 ≤ x ∧ x%2 = 1) :
    (L.map (fun x => 5*x+3)).prod^3 ≤ (L.length+1)*(5^L.length*L.prod)^3 := by
  let le := fun a b : ℕ => decide (a ≤ b)
  have hp := List.mergeSort_perm L le
  have nod : (L.mergeSort le).Pairwise (· ≠ ·) := hp.nodup_iff.mpr hn
  have ord := List.pairwise_mergeSort (le := le)
    (by simp [le]; omega) (by simp [le]; omega) L
  have lt : (L.mergeSort le).Pairwise (· < ·) :=
    (ord.and nod).imp (by simp [le]; omega)
  have hb := sorted_bound _ 0 lt (fun x hx => h x (hp.mem_iff.mp hx))
  rw [(hp.map _).prod_eq, hp.length_eq, hp.prod_eq] at hb
  simpa using hb

variable (U G : ℕ → ℕ)

lemma odd_strip (x : ℕ) (hx : x%2 = 1) :
    x.divMaxPow 2 = x ∧ padicValNat 2 x = 0 := by
  have h := Nat.maxPowDvdDiv_of_not_dvd (p := 2) (n := x) (by omega)
  exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩

lemma strip (x y g : ℕ) (hy : y%2 = 1) (e : 5*x+3 = 2^g*y) :
    (5*x+3).divMaxPow 2 = y ∧ padicValNat 2 (5*x+3) = g := by
  rw [e, Nat.divMaxPow_base_pow_mul (by decide : 2 ≠ 0),
    padicValNat_base_pow_mul (by decide : 1 < 2) (by omega : y ≠ 0),
    (odd_strip _ hy).1, (odd_strip _ hy).2, zero_add]
  exact ⟨rfl,rfl⟩

variable (h0 : U 0 = 7) (hu : ∀ i, U (i+1) = (5*U i+3).divMaxPow 2)
  (hg : ∀ i, G i = padicValNat 2 (5*U i+3))

/-- Peel the last term before cancelling its power of two. -/
lemma peel (B j t v : ℕ) (lt : j < t)
    (e : 5*B+3*2^j = 2^t*v) :
    ∃ u, u%2 = 1 ∧ B = 2^j*u ∧ 5*u+3 = 2^(t-j)*v := by
  have ht : 2^t = 2^j*2^(t-j) := by rw [← pow_add, Nat.add_sub_of_le lt.le]
  rw [ht, mul_assoc] at e
  have hd : 2^j ∣ B := by
    apply ((show Nat.Coprime 2 5 by decide).pow_left j).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_left (2^j) 3)).mpr
    exact ⟨_, e⟩
  obtain ⟨u, rfl⟩ := hd
  have he : 5*u+3 = 2^(t-j)*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^j by positivity)
    rw [← e]; ring
  have two : 2 ∣ 5*u+3 := he.symm ▸ dvd_mul_of_dvd_left
    (dvd_pow_self 2 (show t-j ≠ 0 by omega)) v
  exact ⟨u, by omega, rfl, he⟩

include h0 hu hg in
lemma decode (L : List ℕ) (t v : ℕ) (hv : v%2 = 1)
    (ord : (L ++ [t]).Pairwise (· < ·))
    (eq : L.foldl (fun b j => 5*b + 3*2^j) 7 = 2^t*v) :
    U L.length = v ∧ ((List.range L.length).map G).sum = t := by
  induction L using List.reverseRecOn generalizing t v with
  | nil =>
    simp only [List.foldl_nil] at eq
    have ht : t = 0 := by
      by_contra h
      have : 2 ∣ 7 := eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 h) v
      omega
    subst t
    simp at eq
    simp [h0,eq]
  | append_singleton l j ih =>
    obtain ⟨ord',_,last⟩ := List.pairwise_append.mp ord
    have lt := last j (by simp) t (by simp)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at eq
    obtain ⟨u,ho,he,hstep⟩ := peel _ j t v lt eq
    obtain ⟨a,b⟩ := ih j u ho ord' he
    obtain ⟨c,d⟩ := strip _ _ _ hv hstep
    simp only [List.length_append, List.length_singleton, hu, List.range_succ,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      a, b, hg l.length, c, d]
    exact ⟨trivial, Nat.add_sub_of_le lt.le⟩

include hu hg in
lemma stay (k : ℕ) (one : U k = 1) (j : ℕ) :
    U (k+j) = 1 ∧ G (k+j) = 3 := by
  have h : U (k+j) = 1 := by
    induction j with
    | zero => exact one
    | succ j ih =>
      rw [← Nat.add_assoc, hu, ih]
      exact (strip 1 1 3 rfl rfl).1
  rw [hg, h]
  exact ⟨rfl, (strip 1 1 3 rfl rfl).2⟩

include hu in
lemma forward (i j : ℕ) (eq : U i = U j) (d : ℕ) : U (i+d) = U (j+d) := by
  induction d with
  | zero => exact eq
  | succ d ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hu (i+d), hu (j+d), ih]

include hu hg in
lemma simple_path (k : ℕ) (he : G k ≠ 3) (hit : U (k+1) = 1) :
    ((List.range (k+1)).map U).Nodup := by
  have no (i : ℕ) (hi : i ≤ k) : U i ≠ 1 := by
    intro h
    have := (stay U G hu hg i h (k-i)).2
    rw [Nat.add_sub_of_le hi] at this
    exact he this
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j _ hj lt eq
  have hj' := List.mem_range.mp hj
  have a := forward U hu i j eq (k+1-j)
  rw [Nat.add_sub_of_le hj'.le, hit] at a
  exact no _ (by omega) a

include hu hg in
lemma factor (i : ℕ) : 2^(G i)*U (i+1) = 5*U i+3 := by
  rw [hu, hg, Nat.pow_padicValNat_mul_divMaxPow]

include h0 hu in
lemma odd_input (i : ℕ) : U i % 2 = 1 := by
  cases i with
  | zero => rw [h0]
  | succ i =>
    rw [hu]
    have h := Nat.not_dvd_divMaxPow (p := 2) (n := 5*U i+3) (by decide) (by omega)
    omega

include h0 hu hg in
lemma telescope (n : ℕ) :
    7*((((List.range n).map U).map (fun x => 5*x+3)).prod) =
    2^((List.range n).map G).sum*U n*((List.range n).map U).prod := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.sum_append, List.sum_singleton, pow_add]
    rw [← mul_assoc 7, ih, ← factor U G hu hg n]
    ring

include h0 hu hg in
lemma lower (k : ℕ) :
    7*5^(k+1) < 2^((List.range (k+1)).map G).sum*U (k+1) := by
  have go (n : ℕ) (h : 7*5^n ≤ 2^((List.range n).map G).sum*U n) :
      7*5^(n+1) < 2^((List.range (n+1)).map G).sum*U (n+1) := by
    simp only [List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, pow_add, pow_one]
    rw [mul_assoc (2^_), factor U G hu hg n, ← mul_assoc 7]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 5 h) (by
      have hp : 0 < 2^((List.range n).map G).sum := by positivity
      nlinarith only [hp])
  induction k with
  | zero => exact go 0 (by simp [h0])
  | succ k ih => exact go _ ih.le

include h0 hu hg in
lemma upper (k : ℕ) (he : G k ≠ 3) (nd : ((List.range (k+1)).map U).Nodup) :
    (2^((List.range (k+1)).map G).sum * U (k+1))^3 ≤ (k+2)*(7*5^(k+1))^3 := by
  let L := (List.range (k+1)).map U
  have good (x : ℕ) (hx : x ∈ L) : 3 ≤ x ∧ x%2 = 1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have h := odd_input U h0 hu i
    have hn : U i ≠ 1 := by
      intro a
      have := (stay U G hu hg i a (k-i)).2
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (List.mem_range.mp hi))] at this
      exact he this
    omega
  have pos : 0 < L.prod := List.prod_pos (fun x hx => by have := good x hx; omega)
  have eq := telescope U G h0 hu hg (k+1)
  have p := product_bound L nd good
  rw [show L.length = k+1 by simp [L]] at p
  apply le_of_mul_le_mul_right _ (pow_pos pos 3)
  rw [← mul_pow, ← eq, mul_pow 7]
  exact (Nat.mul_le_mul_left (7^3) p).trans (by apply le_of_eq; ring)

include h0 hu hg in
/-- A block of d threes forces the entering value to be 1 modulo 8^d. -/
lemma block (i d : ℕ) (hb : ∀ j < d, G (i+j) = 3) :
    8^d ∣ U i - 1 := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hd := ih (i+1) (by
      intro j hj
      rw [Nat.add_assoc]
      exact hb (1+j) (by omega))
    have h := factor U G hu hg i
    rw [show G i = 3 from hb 0 (Nat.zero_lt_succ d)] at h
    have hi := odd_input U h0 hu i
    have hi' := odd_input U h0 hu (i+1)
    apply ((show Nat.Coprime 8 5 by decide).pow_left (d+1)).dvd_of_dvd_mul_left
    rw [show 5*(U i-1) = 8*(U (i+1)-1) by omega, pow_succ', mul_dvd_mul_iff_left
      (by decide : (8:ℕ) ≠ 0)]
    exact hd

include h0 hu hg in
/-- At a given total exponent the following finite test is exact.
    This also justifies using a shorter test in the upper window. -/
lemma run_test (k d : ℕ) (he : G k ≠ 3) (nd : ((List.range (k+1)).map U).Nodup)
    (cut : (k+2)*(7*5^(k+1))^3 < (2^((List.range (k+1)).map G).sum * 8^d)^3) :
    (∀ j < d, G (k+1+j) = 3) ↔ U (k+1) = 1 := by
  refine ⟨fun hb => ?_,fun h j _ => (stay U G hu hg _ h j).2⟩
  have dv := block U G h0 hu hg _ d hb
  have hi := odd_input U h0 hu (k+1)
  by_contra h
  have le : 8^d ≤ U (k+1) := (Nat.le_of_dvd (by omega) dv).trans (by omega)
  exact (not_le_of_gt cut) ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) 3).trans
    (upper U G h0 hu hg k he nd))

include h0 hu hg in
lemma encode (k : ℕ) :
    ∃ L : List ℕ, (L ++ [((List.range k).map G).sum]).Pairwise (· < ·) ∧
      L.foldl (fun b j => 5*b+3*2^j) 7 = 2^((List.range k).map G).sum*U k := by
  induction k with
  | zero => exact ⟨[], by simp, by simp [h0]⟩
  | succ k ih =>
    obtain ⟨L,ord,h⟩ := ih
    let t := ((List.range k).map G).sum
    have hgpos : 0 < G k := by
      have a := factor U G hu hg k
      have := odd_input U h0 hu k
      have := odd_input U h0 hu (k+1)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,pow_zero,one_mul] at a
      omega
    rw [List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    refine ⟨L ++ [t], List.pairwise_append.mpr ⟨ord, by simp, ?_⟩, ?_⟩
    · intro i hi j hj
      simp only [List.mem_singleton] at hj
      subst j
      rcases List.mem_append.mp hi with hL|ht
      · exact lt_trans ((List.pairwise_append.mp ord).2.2 i hL t (by simp [t]))
          (Nat.lt_add_of_pos_right hgpos)
      · rw [List.mem_singleton.mp ht]
        exact Nat.lt_add_of_pos_right hgpos
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil,h,pow_add,
        mul_assoc, factor U G hu hg k]
      unfold t
      ring

include h0 hu hg in
lemma exclude_hit (safe : OMA.R_tag_system_11111_20_1_R1.H2) (k : ℕ)
    (gap : G k % 20 = 15) (hit : U (k+1) = 1) : False := by
  obtain ⟨L,ord,h⟩ := encode U G h0 hu hg k
  have a := factor U G hu hg k
  rw [hit, mul_one] at a
  apply safe L _ (G k / 20) ord
  rw [h, pow_add, show 20*(G k/20)+15 = G k by omega, a]
  ring

end

lemma cutoff (x B P q : ℕ) (hq : 0 < q) (hb : 0 < B) (h : q*B ≤ P) :
    x*B^3 < (P*8^(Nat.log 512 (x/q^3)+1))^3 := by
  let d := Nat.log 512 (x/q^3)+1
  have hd : x/q^3 < 512^d := Nat.lt_pow_succ_log_self (by decide) _
  have hx := (Nat.div_lt_iff_lt_mul (pow_pos hq 3)).mp hd
  calc
    _ < (512^d*q^3)*B^3 := Nat.mul_lt_mul_of_pos_right hx (pow_pos hb 3)
    _ = (q*B*8^d)^3 := by
      rw [show (512:ℕ) = 8^3 by rfl, ← pow_mul, Nat.mul_comm 3 d, pow_mul]
      ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 3

/-- Both finite-pattern exclusions are necessary as well as sufficient. -/
theorem necessary (safe : OMA.R_tag_system_11111_20_1_R1.H2) : H1 ∧ H2 := by
  let U := fun i : ℕ => (fun x : ℕ => (5*x+3).divMaxPow 2)^[i] 7
  let G := fun i => padicValNat 2 (5*U i+3)
  have h0 : U 0 = 7 := rfl
  have hu : ∀ i, U (i+1) = (5*U i+3).divMaxPow 2 :=
    fun i => Function.iterate_succ_apply' _ i _
  have hg : ∀ i, G i = padicValNat 2 (5*U i+3) := fun _ => rfl
  have miss (k q : ℕ) (hq : 0 < q)
      (nd : ((List.range (k+1)).map U).Nodup) (gap : G k % 20 = 15)
      (lo : q*(7*5^(k+1)) ≤ 2^((List.range (k+1)).map G).sum) :
      ∃ j ≤ Nat.log 512 ((k+2)/q^3), G (k+1+j) ≠ 3 := by
    by_contra! h
    have hit := (run_test U G h0 hu hg k _ (by omega) nd
      (cutoff _ _ _ q hq (by positivity) lo)).mp
      (fun j hj => h j (Nat.le_of_lt_succ hj))
    exact exclude_hit U G h0 hu hg safe k gap hit
  constructor
  · intro k P B nd gap lo _
    have h := miss k 1 (by decide) nd gap (by rw [one_mul]; exact lo.le)
    simpa only [one_pow, Nat.div_one] using h
  · intro k P B nd gap lo _
    exact miss k 2 (by decide) nd gap lo

theorem main : H1 → H2 → OMA.R_tag_system_11111_20_1_R1.H2 := by
  intro a b L t r ord eq
  let U := fun i : ℕ => (fun x : ℕ => (5*x+3).divMaxPow 2)^[i] 7
  let G := fun i => padicValNat 2 (5*U i+3)
  have h0 : U 0 = 7 := rfl
  have hu : ∀ i, U (i+1) = (5*U i+3).divMaxPow 2 :=
    fun i => Function.iterate_succ_apply' _ i _
  have hg : ∀ i, G i = padicValNat 2 (5*U i+3) := fun _ => rfl
  obtain ⟨u,ho,hf,he⟩ := peel (L.foldl (fun b j => 5*b + 3*2^j) 7) t (t+(20*r+15)) 1 (by omega) (by rw [mul_one]; exact eq)
  obtain ⟨hu',_⟩ := decode U G h0 hu hg L t u ho ord hf
  obtain ⟨h1,h2⟩ := strip _ _ _ rfl he
  let k := L.length
  have hit : U (k+1) = 1 := by rw [hu, show U k = u from hu', h1]
  have gap : G k % 20 = 15 := by
    rw [hg, show U k = u from hu', h2]
    omega
  have ne : G k ≠ 3 := by omega
  have nd := simple_path U G hu hg k ne hit
  let P := 2^((List.range (k+1)).map G).sum
  let B := 7*5^(k+1)
  have lo : B < P := by simpa only [hit, mul_one] using lower U G h0 hu hg k
  have hi : P^3 ≤ (k+2)*B^3 := by
    simpa only [hit, mul_one] using upper U G h0 hu hg k ne nd
  have test (q : ℕ) (hq : 0 < q) (h : q*B ≤ P) :
      ∀ j < Nat.log 512 ((k+2)/q^3)+1, G (k+1+j) = 3 :=
    (run_test U G h0 hu hg k _ ne nd
      (cutoff (k+2) B P q hq (by unfold B; positivity) h)).mpr hit
  by_cases small : P < 2*B
  · obtain ⟨j,hj,bad⟩ := a k nd gap lo small
    exact bad (test 1 (by decide) (by simpa using lo.le) j (by simpa using hj))
  · obtain ⟨j,hj,bad⟩ := b k nd gap (le_of_not_gt small) hi
    exact bad (test 2 (by decide) (le_of_not_gt small) j (Nat.lt_succ_of_le hj))

end OMA.R_tag_system_11111_20_1_R1_H2_R1
