import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R2_H1_R1

-- Step opg-hamiltonicity-of-cayley-graphs.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction opg-hamiltonicity-of-cayley-graphs.R1.H2.R2.H1.R1
-- Credit: @Tariq-Ziyad

open OMA.S_opg_hamiltonicity_of_cayley_graphs

namespace OMA.CayleyLe10

/-! ### Part 1: Turning a bijective cyclic ordering into a Hamiltonian cycle -/

private def mkWalk {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : Fin n → V)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ (d k : ℕ), k + d = n → G.Walk (v ⟨k % n, Nat.mod_lt _ hn⟩) (v ⟨0, hn⟩)
  | 0, k, hk =>
    have hmod : k % n = 0 := by rw [show k = n by omega, Nat.mod_self]
    SimpleGraph.Walk.nil.copy (by congr 1; exact Fin.ext hmod.symm) rfl
  | d + 1, k, hk =>
    have hlt : k < n := by omega
    have h1 : G.Adj (v ⟨k % n, Nat.mod_lt _ hn⟩) (v ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) := by
      have h0 := hadj ⟨k % n, Nat.mod_lt _ hn⟩
      simpa [Nat.mod_eq_of_lt hlt] using h0
    SimpleGraph.Walk.cons h1 (mkWalk hn v hadj d (k + 1) (by omega))

private lemma mkWalk_support {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : Fin n → V)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩))
    (d k : ℕ) (hk : k + d = n) :
    (mkWalk hn v hadj d k hk).support =
      (List.range' k d).map (fun i => v ⟨i % n, Nat.mod_lt _ hn⟩) ++ [v ⟨0, hn⟩] := by
  induction d generalizing k with
  | zero =>
    simp [mkWalk]
  | succ d ih =>
    simp only [mkWalk, SimpleGraph.Walk.support_cons, List.range'_succ, List.map_cons,
      List.cons_append]
    rw [ih (k + 1) (by omega)]

private lemma mkWalk_edges {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : Fin n → V)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩))
    (d k : ℕ) (hk : k + d = n) :
    (mkWalk hn v hadj d k hk).edges =
      (List.range' k d).map (fun i =>
        s(v ⟨i % n, Nat.mod_lt _ hn⟩, v ⟨(i + 1) % n, Nat.mod_lt _ hn⟩)) := by
  induction d generalizing k with
  | zero =>
    simp [mkWalk]
  | succ d ih =>
    simp only [mkWalk, SimpleGraph.Walk.edges_cons, List.range'_succ, List.map_cons]
    rw [ih (k + 1) (by omega)]

private lemma isHamiltonian_of_cycle_bij {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn3 : 3 ≤ n) (v : Fin n → V)
    (hbij : Function.Bijective v)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    G.IsHamiltonian := by
  intro _
  have hn : 0 < n := by omega
  let q : G.Walk (v ⟨1 % n, Nat.mod_lt _ hn⟩) (v ⟨0, hn⟩) :=
    mkWalk hn v hadj (n - 1) 1 (by omega)
  have h01 : G.Adj (v ⟨0, hn⟩) (v ⟨1 % n, Nat.mod_lt _ hn⟩) := by
    simpa using hadj ⟨0, hn⟩
  let p : G.Walk (v ⟨0, hn⟩) (v ⟨0, hn⟩) := SimpleGraph.Walk.cons h01 q
  have hq_supp : q.support =
      (List.range' 1 (n - 1)).map (fun i => v ⟨i % n, Nat.mod_lt _ hn⟩) ++ [v ⟨0, hn⟩] :=
    mkWalk_support hn v hadj (n - 1) 1 (by omega)
  have hq_nodup : q.support.Nodup := by
    rw [hq_supp, List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · apply List.Nodup.map_on
      · intro i hi j hj hij
        rw [List.mem_range'_1] at hi hj
        have hfin : (⟨i % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨j % n, Nat.mod_lt _ hn⟩ :=
          hbij.1 hij
        have hval : i % n = j % n := congrArg Fin.val hfin
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact hval
      · exact List.nodup_range'
    · intro x hx y hy
      rw [List.mem_map] at hx
      rw [List.mem_singleton] at hy
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.mem_range'_1] at hi
      subst hy
      intro heq
      have hfin : (⟨i % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := hbij.1 heq
      have hval : i % n = 0 := congrArg Fin.val hfin
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have hp_edges_nodup : p.edges.Nodup := by
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, SimpleGraph.Walk.edges_nodup_of_support_nodup hq_nodup⟩
    rw [mkWalk_edges hn v hadj (n - 1) 1 (by omega), List.mem_map]
    rintro ⟨i, hi, heq⟩
    rw [List.mem_range'_1] at hi
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hfin := hbij.1 h1
      have hval : i % n = 0 := congrArg Fin.val hfin
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have hfin1 := hbij.1 h1
      have hfin2 := hbij.1 h2
      have hv1 : i % n = 1 % n := congrArg Fin.val hfin1
      have hv2 : (i + 1) % n = 0 := congrArg Fin.val hfin2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
      subst hv1
      rw [Nat.mod_eq_of_lt (by omega)] at hv2
      omega
  have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
    dsimp [p]
    intro h
    cases h
  have hp_cycle : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨hp_edges_nodup⟩, hp_ne_nil, ?_⟩
    simpa [p] using hq_nodup
  have hp_tail_ham : p.tail.IsHamiltonian := by
    intro x
    have htail_supp : p.tail.support = q.support := by
      simp [p, SimpleGraph.Walk.tail_cons]
    rw [htail_supp]
    have hx_mem : x ∈ q.support := by
      obtain ⟨idx, rfl⟩ := hbij.2 x
      rw [hq_supp, List.mem_append]
      by_cases h0 : idx.val = 0
      · right
        rw [List.mem_singleton]
        congr 1
        exact Fin.ext h0
      · left
        rw [List.mem_map]
        refine ⟨idx.val, ?_, ?_⟩
        · rw [List.mem_range'_1]
          exact ⟨by omega, by omega⟩
        · congr 1
          exact Fin.ext (Nat.mod_eq_of_lt idx.isLt)
    exact List.count_eq_one_of_mem hq_nodup hx_mem
  exact ⟨v ⟨0, hn⟩, p, ⟨hp_cycle, hp_tail_ham⟩⟩

/-! ### Part 2: Elementary group theory for non-abelian groups of order ≤ 10 -/

private lemma comm_of_closure_pair {G : Type} [Group G] {x y : G}
    (hxy : x * y = y * x) (htop : Subgroup.closure ({x, y} : Set G) = ⊤) :
    ∀ u v : G, u * v = v * u := by
  have hx_cent : ∀ w : G, x * w = w * x := by
    have hle : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.centralizer ({x} : Set G) := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · simp [Subgroup.mem_centralizer_iff]
      · simp [Subgroup.mem_centralizer_iff, hxy]
    intro w
    have hw : w ∈ Subgroup.centralizer ({x} : Set G) := hle (htop ▸ Subgroup.mem_top w)
    exact Subgroup.mem_centralizer_iff.mp hw x rfl
  have hy_cent : ∀ w : G, y * w = w * y := by
    have hle : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.centralizer ({y} : Set G) := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · simp [Subgroup.mem_centralizer_iff, hxy.symm]
      · simp [Subgroup.mem_centralizer_iff]
    intro w
    have hw : w ∈ Subgroup.centralizer ({y} : Set G) := hle (htop ▸ Subgroup.mem_top w)
    exact Subgroup.mem_centralizer_iff.mp hw y rfl
  intro u v
  have hle : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.centralizer ({u} : Set G) := by
    rw [Subgroup.closure_le]
    rintro z (rfl | rfl)
    · simp [Subgroup.mem_centralizer_iff, (hx_cent u).symm]
    · simp [Subgroup.mem_centralizer_iff, (hy_cent u).symm]
  have hv : v ∈ Subgroup.centralizer ({u} : Set G) := hle (htop ▸ Subgroup.mem_top v)
  exact Subgroup.mem_centralizer_iff.mp hv u rfl

private lemma exists_order_half {G : Type} [Group G] [Fintype G]
    (hle : Fintype.card G ≤ 10) (hge : 3 ≤ Fintype.card G)
    (hnp : ¬ (Fintype.card G).Prime)
    (hna : ¬ ∀ x y : G, x * y = y * x) :
    ∃ (m : ℕ) (a : G), (m = 3 ∨ m = 4 ∨ m = 5) ∧ Fintype.card G = 2 * m ∧ orderOf a = m := by
  have hnot_sq : ∀ p : ℕ, p.Prime → Fintype.card G ≠ p ^ 2 := by
    intro p hp hcard
    have : Fact p.Prime := ⟨hp⟩
    have hnc : Nat.card G = p ^ 2 := by rw [Nat.card_eq_fintype_card, hcard]
    let cg : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hnc
    exact hna fun x y => @mul_comm G cg.toCommMagma x y
  have hc4 : Fintype.card G ≠ 4 := hnot_sq 2 (by decide)
  have hc9 : Fintype.card G ≠ 9 := hnot_sq 3 (by decide)
  have hc3 : Fintype.card G ≠ 3 := fun h => hnp (h ▸ by decide)
  have hc5 : Fintype.card G ≠ 5 := fun h => hnp (h ▸ by decide)
  have hc7 : Fintype.card G ≠ 7 := fun h => hnp (h ▸ by decide)
  have hcases : Fintype.card G = 6 ∨ Fintype.card G = 8 ∨ Fintype.card G = 10 := by omega
  rcases hcases with h6 | h8 | h10
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card 3 (by rw [h6]; decide)
    exact ⟨3, a, Or.inl rfl, by omega, ha⟩
  · have hex4 : ∃ a : G, orderOf a = 4 := by
      by_contra hno4
      push Not at hno4
      have hsq : ∀ x : G, x * x = 1 := by
        intro x
        have hdvd : orderOf x ∣ 8 := h8 ▸ orderOf_dvd_card
        have hne8 : orderOf x ≠ 8 := by
          intro hx8
          have htop : Subgroup.zpowers x = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            rw [Nat.card_zpowers, hx8, Nat.card_eq_fintype_card, h8]
          apply hna
          intro u v
          obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top u)
          obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top v)
          rw [← zpow_add, ← zpow_add, add_comm]
        have hne4 : orderOf x ≠ 4 := hno4 x
        have hpos : 0 < orderOf x := orderOf_pos x
        have hle8 : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hdvd
        have h12 : orderOf x = 1 ∨ orderOf x = 2 := by
          interval_cases hox : orderOf x <;> simp_all
        rcases h12 with h1 | h2
        · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
          simp [hx1]
        · have hp2 : x ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one x
          simpa [sq] using hp2
      have hinv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hsq z)
      apply hna
      intro x y
      calc
        x * y = (x * y)⁻¹ := (hinv (x * y)).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hinv y, hinv x]
    obtain ⟨a, ha⟩ := hex4
    exact ⟨4, a, Or.inr (Or.inl rfl), by omega, ha⟩
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card 5 (by rw [h10]; decide)
    exact ⟨5, a, Or.inr (Or.inr rfl), by omega, ha⟩

private lemma pow_eq_pow_mod {G : Type} [Group G] {a : G} {m : ℕ}
    (ha : orderOf a = m) (n : ℕ) : a ^ n = a ^ (n % m) := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, ← ha, pow_orderOf_eq_one, one_pow, one_mul]

private lemma mem_zpowers_exists_lt {G : Type} [Group G] {a : G} {m : ℕ}
    (hm : 0 < m) (ha : orderOf a = m) {h : G} (hh : h ∈ Subgroup.zpowers a) :
    ∃ k : ℕ, k < m ∧ h = a ^ k := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  have hainv : a⁻¹ = a ^ (m - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hm, ← ha, pow_orderOf_eq_one]
  cases z with
  | ofNat n =>
    refine ⟨n % m, Nat.mod_lt n hm, ?_⟩
    change a ^ (n : ℤ) = a ^ (n % m)
    rw [zpow_natCast, pow_eq_pow_mod ha n]
  | negSucc n =>
    let e := (m - 1) * (n + 1)
    refine ⟨e % m, Nat.mod_lt e hm, ?_⟩
    rw [zpow_negSucc, ← inv_pow, hainv, ← pow_mul, pow_eq_pow_mod ha e]

private lemma conj_pow_eq {G : Type} [Group G] (y a : G) (k : ℕ) :
    y * a ^ k * y⁻¹ = (y * a * y⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    group

private lemma index_two_mul_inv_mem {G : Type} [Group G] {H : Subgroup G}
    (hidx : H.index = 2) {u v : G} (hu : u ∉ H) (hv : v ∉ H) : u * v⁻¹ ∈ H := by
  obtain ⟨t, ht⟩ := Subgroup.index_eq_two_iff.mp hidx
  have hut : u * t ∈ H := by
    rcases ht u with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1
    · exact absurd h2 hu
  have hvt : v * t ∈ H := by
    rcases ht v with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1
    · exact absurd h2 hv
  have hprod := H.mul_mem hut (H.inv_mem hvt)
  simpa [mul_assoc] using hprod

private lemma conj_inv_eq {G : Type} [Group G] [Fintype G] {m : ℕ} {a y : G}
    (hm : m = 3 ∨ m = 4 ∨ m = 5) (hcard : Fintype.card G = 2 * m)
    (ha : orderOf a = m) (hna : ¬ ∀ u v : G, u * v = v * u)
    (hy : y ∉ Subgroup.zpowers a) :
    ∀ h ∈ Subgroup.zpowers a, y⁻¹ * h * y = h⁻¹ := by
  set H := Subgroup.zpowers a
  have hmpos : 0 < m := by omega
  have hidx : H.index = 2 := by
    have hmul := Subgroup.index_mul_card H
    rw [Nat.card_zpowers, ha, Nat.card_eq_fintype_card, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hmpos hmul
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hy2 : y * y ∈ H := by
    have hyinv : y⁻¹ ∉ H := fun h => hy (by simpa using H.inv_mem h)
    simpa using index_two_mul_inv_mem hidx hy hyinv
  have hconj_mem : y * a * y⁻¹ ∈ H := hnorm.conj_mem a (Subgroup.mem_zpowers a) y
  obtain ⟨k, hk_lt, hk_eq⟩ := mem_zpowers_exists_lt hmpos ha hconj_mem
  have hy2_comm : (y * y) * a = a * (y * y) := by
    obtain ⟨r, _, hr⟩ := mem_zpowers_exists_lt hmpos ha hy2
    rw [hr, ← pow_succ', ← pow_succ]
  have ha_eq : a ^ (k * k) = a ^ 1 := by
    have h1 : (y * y) * a * (y * y)⁻¹ = a := by
      rw [hy2_comm]
      group
    have h2 : (y * y) * a * (y * y)⁻¹ = y * (y * a * y⁻¹) * y⁻¹ := by group
    rw [h2, hk_eq, conj_pow_eq, hk_eq, ← pow_mul] at h1
    simpa using h1
  have hmod : (k * k) % m = 1 % m := by
    have hme := pow_eq_pow_iff_modEq.mp ha_eq
    rw [ha] at hme
    exact hme
  have hk_cases : k = 1 ∨ k = m - 1 := by
    rcases hm with rfl | rfl | rfl <;> interval_cases k <;> simp_all
  rcases hk_cases with rfl | hk_eq_m1
  · exfalso
    have hya : y * a = a * y := by
      have h1 : y * a * y⁻¹ = a := by simpa using hk_eq
      calc
        y * a = (y * a * y⁻¹) * y := by group
        _ = a * y := by rw [h1]
    have htop : Subgroup.closure ({a, y} : Set G) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      by_cases hg : g ∈ H
      · obtain ⟨r, _, rfl⟩ := mem_zpowers_exists_lt hmpos ha hg
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) r
      · have hgy : g * y⁻¹ ∈ H := index_two_mul_inv_mem hidx hg hy
        obtain ⟨r, _, hr⟩ := mem_zpowers_exists_lt hmpos ha hgy
        have hg_eq : g = a ^ r * y := by
          calc
            g = (g * y⁻¹) * y := by group
            _ = a ^ r * y := by rw [hr]
        rw [hg_eq]
        exact Subgroup.mul_mem _
          (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) r)
          (Subgroup.subset_closure (by simp))
    exact hna (comm_of_closure_pair hya.symm htop)
  · have hya_inv : y * a * y⁻¹ = a⁻¹ := by
      rw [hk_eq, hk_eq_m1]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ← ha, pow_orderOf_eq_one]
    have hya_inv' : y⁻¹ * a * y = a⁻¹ := by
      have h1 : (y * a * y⁻¹)⁻¹ = (a⁻¹)⁻¹ := congrArg Inv.inv hya_inv
      have h2 : y * a⁻¹ * y⁻¹ = a := by
        simpa [mul_assoc] using h1
      calc
        y⁻¹ * a * y = y⁻¹ * (y * a⁻¹ * y⁻¹) * y := by rw [h2]
        _ = a⁻¹ := by group
    intro h hh
    obtain ⟨r, _, rfl⟩ := mem_zpowers_exists_lt hmpos ha hh
    have hstep : y⁻¹ * a ^ r * y = (y⁻¹ * a * y) ^ r := by
      have h0 := conj_pow_eq y⁻¹ a r
      simpa using h0
    rw [hstep, hya_inv', inv_pow]

/-! ### Part 3: Building the Hamiltonian cycle in both cases -/

private lemma cayley_adj_of_mul {G : Type} [Group G] {S : Set G} {u v : G}
    (hne : u ≠ v) (hmem : u⁻¹ * v ∈ S ∨ v⁻¹ * u ∈ S) : (cayley S).Adj u v :=
  ⟨hne, hmem⟩

private lemma hamiltonian_case1 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} {m : ℕ} {a x y : G}
    (hm : m = 3 ∨ m = 4 ∨ m = 5) (hcard : Fintype.card G = 2 * m)
    (ha : orderOf a = m) (hna : ¬ ∀ u v : G, u * v = v * u)
    (hxS : x ∈ S) (hyS : y ∈ S)
    (hxH : x ∈ Subgroup.zpowers a) (hxord : orderOf x = m)
    (hyH : y ∉ Subgroup.zpowers a) :
    (cayley S).IsHamiltonian := by
  set H := Subgroup.zpowers a
  have h2m3 : 3 ≤ 2 * m := by omega
  have hconj : y⁻¹ * x * y = x⁻¹ := conj_inv_eq hm hcard ha hna hyH x hxH
  have hconj_inv : y⁻¹ * x⁻¹ * y = x := by
    calc
      y⁻¹ * x⁻¹ * y = (y⁻¹ * x * y)⁻¹ := by group
      _ = (x⁻¹)⁻¹ := by rw [hconj]
      _ = x := inv_inv x
  have hy_ne1 : y ≠ 1 := fun h1 => hyH (h1 ▸ H.one_mem)
  let v : Fin (2 * m) → G := fun i =>
    if i.val < m then x ^ i.val else x ^ (2 * m - 1 - i.val) * y
  have hv_inH : ∀ k : ℕ, x ^ k ∈ H := fun k => H.pow_mem hxH k
  have hv_notH : ∀ k : ℕ, x ^ k * y ∉ H := by
    intro k hmem
    have hy' : y = (x ^ k)⁻¹ * (x ^ k * y) := by group
    exact hyH (hy' ▸ H.mul_mem (H.inv_mem (hv_inH k)) hmem)
  have hpow_inj : ∀ i j : ℕ, i < m → j < m → x ^ i = x ^ j → i = j := by
    intro i j hi hj heq
    have hme := pow_eq_pow_iff_modEq.mp heq
    rw [hxord] at hme
    change i % m = j % m at hme
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hme
  have hv_inj : Function.Injective v := by
    intro i j hij
    dsimp [v] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hpow_inj i.val j.val hi hj hij)
    · exact absurd (hij ▸ hv_inH i.val) (hv_notH (2 * m - 1 - j.val))
    · exact absurd (hij.symm ▸ hv_inH j.val) (hv_notH (2 * m - 1 - i.val))
    · have hmul : x ^ (2 * m - 1 - i.val) = x ^ (2 * m - 1 - j.val) := mul_right_cancel hij
      have heq := hpow_inj _ _ (by omega) (by omega) hmul
      exact Fin.ext (by omega)
  have hv_bij : Function.Bijective v := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hv_inj, by rw [Fintype.card_fin, hcard]⟩
  apply isHamiltonian_of_cycle_bij (cayley S) h2m3 v hv_bij
  intro i
  have hi_lt : i.val < 2 * m := i.isLt
  by_cases h1 : i.val + 1 < m
  · have hmod : (i.val + 1) % (2 * m) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hvi : v i = x ^ i.val := by simp [v, show i.val < m by omega]
    have hvn : v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = x ^ (i.val + 1) := by
      simp [v, hmod, h1]
    rw [hvi, hvn]
    refine cayley_adj_of_mul ?_ (Or.inl ?_)
    · intro heq
      have := hpow_inj i.val (i.val + 1) (by omega) h1 heq
      omega
    · rw [pow_succ]
      simpa [mul_assoc] using hxS
  · by_cases h2 : i.val = m - 1
    · have hmod : (i.val + 1) % (2 * m) = m := by
        rw [h2, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
      have hvi : v i = x ^ (m - 1) := by simp [v, h2, show m - 1 < m by omega]
      have hvn : v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = x ^ (m - 1) * y := by
        simp only [v, hmod, lt_self_iff_false, ↓reduceIte]
        have : 2 * m - 1 - m = m - 1 := by omega
        rw [this]
      rw [hvi, hvn]
      refine cayley_adj_of_mul ?_ (Or.inl ?_)
      · intro heq
        exact hv_notH (m - 1) (heq ▸ hv_inH (m - 1))
      · simpa [mul_assoc] using hyS
    · by_cases h3 : i.val + 1 < 2 * m
      · have hmod : (i.val + 1) % (2 * m) = i.val + 1 := Nat.mod_eq_of_lt h3
        have hvi : v i = x ^ (2 * m - 1 - i.val) * y := by
          simp [v, show ¬ i.val < m by omega]
        have hvn : v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ =
            x ^ (2 * m - 1 - (i.val + 1)) * y := by
          simp [v, hmod, show ¬ i.val + 1 < m by omega]
        rw [hvi, hvn]
        set k := 2 * m - 1 - (i.val + 1)
        have hk : 2 * m - 1 - i.val = k + 1 := by omega
        rw [hk]
        refine cayley_adj_of_mul ?_ (Or.inl ?_)
        · intro heq
          have hmul : x ^ (k + 1) = x ^ k := mul_right_cancel heq
          have := hpow_inj (k + 1) k (by omega) (by omega) hmul
          omega
        · have hdiff : (x ^ (k + 1) * y)⁻¹ * (x ^ k * y) = x := by
            calc
              (x ^ (k + 1) * y)⁻¹ * (x ^ k * y)
                  = y⁻¹ * ((x ^ k * x)⁻¹ * x ^ k) * y := by rw [pow_succ]; group
              _ = y⁻¹ * x⁻¹ * y := by group
              _ = x := hconj_inv
          rw [hdiff]
          exact hxS
      · have hi_last : i.val = 2 * m - 1 := by omega
        have hmod : (i.val + 1) % (2 * m) = 0 := by
          rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hvi : v i = y := by
          simp [v, hi_last, show ¬ (2 * m - 1) < m by omega]
        have hvn : v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = 1 := by
          simp [v, hmod, show 0 < m by omega]
        rw [hvi, hvn]
        refine cayley_adj_of_mul hy_ne1 (Or.inr ?_)
        simpa using hyS

private lemma hamiltonian_case2 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} {m : ℕ} {a y₁ y₂ : G}
    (hm : m = 3 ∨ m = 4 ∨ m = 5) (hcard : Fintype.card G = 2 * m)
    (hy₁S : y₁ ∈ S) (hy₂S : y₂ ∈ S)
    (hy₁H : y₁ ∉ Subgroup.zpowers a)
    (hgH : y₁ * y₂⁻¹ ∈ Subgroup.zpowers a) (hgord : orderOf (y₁ * y₂⁻¹) = m) :
    (cayley S).IsHamiltonian := by
  set H := Subgroup.zpowers a
  set g := y₁ * y₂⁻¹
  have h2m3 : 3 ≤ 2 * m := by omega
  let v : Fin (2 * m) → G := fun i =>
    if i.val % 2 = 0 then g ^ (i.val / 2) else g ^ (i.val / 2) * y₁
  have hv_inH : ∀ k : ℕ, g ^ k ∈ H := fun k => H.pow_mem hgH k
  have hv_notH : ∀ k : ℕ, g ^ k * y₁ ∉ H := by
    intro k hmem
    have hy' : y₁ = (g ^ k)⁻¹ * (g ^ k * y₁) := by group
    exact hy₁H (hy' ▸ H.mul_mem (H.inv_mem (hv_inH k)) hmem)
  have hpow_inj : ∀ i j : ℕ, i < m → j < m → g ^ i = g ^ j → i = j := by
    intro i j hi hj heq
    have hme := pow_eq_pow_iff_modEq.mp heq
    rw [hgord] at hme
    change i % m = j % m at hme
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hme
  have hv_inj : Function.Injective v := by
    intro i j hij
    dsimp [v] at hij
    split_ifs at hij with hi hj hj
    · have heq := hpow_inj (i.val / 2) (j.val / 2) (by omega) (by omega) hij
      exact Fin.ext (by omega)
    · exact absurd (hij ▸ hv_inH (i.val / 2)) (hv_notH (j.val / 2))
    · exact absurd (hij.symm ▸ hv_inH (j.val / 2)) (hv_notH (i.val / 2))
    · have hmul : g ^ (i.val / 2) = g ^ (j.val / 2) := mul_right_cancel hij
      have heq := hpow_inj (i.val / 2) (j.val / 2) (by omega) (by omega) hmul
      exact Fin.ext (by omega)
  have hv_bij : Function.Bijective v := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hv_inj, by rw [Fintype.card_fin, hcard]⟩
  apply isHamiltonian_of_cycle_bij (cayley S) h2m3 v hv_bij
  intro i
  have hi_lt : i.val < 2 * m := i.isLt
  by_cases heven : i.val % 2 = 0
  · have hmod : (i.val + 1) % (2 * m) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hvi : v i = g ^ (i.val / 2) := by simp [v, heven]
    have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
    have hvn : v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = g ^ (i.val / 2) * y₁ := by
      simp [v, hmod, show (i.val + 1) % 2 ≠ 0 by omega, hdiv]
    rw [hvi, hvn]
    refine cayley_adj_of_mul ?_ (Or.inl ?_)
    · intro heq
      exact hv_notH (i.val / 2) (heq ▸ hv_inH (i.val / 2))
    · simpa [mul_assoc] using hy₁S
  · have hvi : v i = g ^ (i.val / 2) * y₁ := by simp [v, heven]
    have hvn : v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = g ^ (i.val / 2 + 1) := by
      by_cases hlast : i.val + 1 < 2 * m
      · have hmod : (i.val + 1) % (2 * m) = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hdiv : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
        simp [v, hmod, show (i.val + 1) % 2 = 0 by omega, hdiv]
      · have hi_eq : i.val = 2 * m - 1 := by omega
        have hmod : (i.val + 1) % (2 * m) = 0 := by
          rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hdiv : i.val / 2 + 1 = m := by omega
        simp only [v, hmod, Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero]
        rw [hdiv, ← hgord, pow_orderOf_eq_one]
    rw [hvi, hvn]
    refine cayley_adj_of_mul ?_ (Or.inr ?_)
    · intro heq
      exact hv_notH (i.val / 2) (heq ▸ hv_inH (i.val / 2 + 1))
    · have hdiff : (g ^ (i.val / 2 + 1))⁻¹ * (g ^ (i.val / 2) * y₁) = y₂ := by
        calc
          (g ^ (i.val / 2 + 1))⁻¹ * (g ^ (i.val / 2) * y₁)
              = ((g ^ (i.val / 2) * g)⁻¹ * g ^ (i.val / 2)) * y₁ := by rw [pow_succ]; group
          _ = g⁻¹ * y₁ := by group
          _ = (y₁ * y₂⁻¹)⁻¹ * y₁ := rfl
          _ = y₂ := by group
      rw [hdiff]
      exact hy₂S

end OMA.CayleyLe10

theorem OMA.solution : OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R2_H1_R1.H1 := by
  intro G _ _ _ hle hge hnp hna _ S hS
  obtain ⟨m, a, hm, hcard, ha⟩ := OMA.CayleyLe10.exists_order_half hle hge hnp hna
  set H := Subgroup.zpowers a
  have hmpos : 0 < m := by omega
  have hidx : H.index = 2 := by
    have hmul := Subgroup.index_mul_card H
    rw [Nat.card_zpowers, ha, Nat.card_eq_fintype_card, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hmpos hmul
  have hex_y : ∃ y ∈ S, y ∉ H := by
    by_contra hall
    push Not at hall
    have hleH : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr hall
    rw [hS] at hleH
    have htop : H = ⊤ := top_unique hleH
    have hcardH : Nat.card H = Nat.card G := by rw [htop, Subgroup.card_top]
    rw [Nat.card_zpowers, ha, Nat.card_eq_fintype_card, hcard] at hcardH
    omega
  obtain ⟨y₁, hy₁S, hy₁H⟩ := hex_y
  by_cases hcase1 : ∃ x ∈ S, x ∈ H ∧ orderOf x = m
  · obtain ⟨x, hxS, hxH, hxord⟩ := hcase1
    exact OMA.CayleyLe10.hamiltonian_case1 hm hcard ha hna hxS hy₁S hxH hxord hy₁H
  · push Not at hcase1
    have hex_y₂ : ∃ y₂ ∈ S, y₂ ∉ H ∧ orderOf (y₁ * y₂⁻¹) = m := by
      by_contra hno
      push Not at hno
      rcases hm with rfl | rfl | rfl
      · have hS_sub : S ⊆ Subgroup.zpowers y₁ := by
          intro z hz
          have hnon_gen : ∀ w ∈ H, orderOf w ≠ 3 → w = 1 := by
            intro w hw hne3
            obtain ⟨r, hr, rfl⟩ := OMA.CayleyLe10.mem_zpowers_exists_lt hmpos ha hw
            interval_cases r
            · simp
            · exfalso; simp [ha] at hne3
            · exfalso; rw [orderOf_pow, ha] at hne3; exact hne3 (by decide)
          by_cases hzH : z ∈ H
          · rw [hnon_gen z hzH (hcase1 z hz hzH)]
            exact Subgroup.one_mem _
          · have hmem : y₁ * z⁻¹ ∈ H := OMA.CayleyLe10.index_two_mul_inv_mem hidx hy₁H hzH
            have h1 := hnon_gen (y₁ * z⁻¹) hmem (hno z hz hzH)
            have hzy : z = y₁ := by
              calc
                z = (y₁ * z⁻¹)⁻¹ * y₁ := by group
                _ = 1⁻¹ * y₁ := by rw [h1]
                _ = y₁ := by simp
            rw [hzy]
            exact Subgroup.mem_zpowers y₁
        have htop : Subgroup.zpowers y₁ = ⊤ :=
          top_unique (hS ▸ (Subgroup.closure_le _).mpr hS_sub)
        apply hna
        intro u v
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top u)
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top v)
        rw [← zpow_add, ← zpow_add, add_comm]
      · have ha2_inv : (a ^ 2)⁻¹ = a ^ 2 := by
          apply inv_eq_of_mul_eq_one_right
          have h4 : a ^ 2 * a ^ 2 = a ^ 4 := by rw [← pow_add]
          rw [h4, ← ha, pow_orderOf_eq_one]
        have ha2_comm : a ^ 2 * y₁ = y₁ * a ^ 2 := by
          have hconj := OMA.CayleyLe10.conj_inv_eq (Or.inr (Or.inl rfl)) hcard ha hna hy₁H
            (a ^ 2) (H.pow_mem (Subgroup.mem_zpowers a) 2)
          rw [ha2_inv] at hconj
          calc
            a ^ 2 * y₁ = y₁ * (y₁⁻¹ * a ^ 2 * y₁) := by group
            _ = y₁ * a ^ 2 := by rw [hconj]
        have hS_sub : S ⊆ Subgroup.closure ({a ^ 2, y₁} : Set G) := by
          intro z hz
          have hnon_gen : ∀ w ∈ H, orderOf w ≠ 4 → w = 1 ∨ w = a ^ 2 := by
            intro w hw hne4
            obtain ⟨r, hr, rfl⟩ := OMA.CayleyLe10.mem_zpowers_exists_lt hmpos ha hw
            interval_cases r
            · left; simp
            · exfalso; simp [ha] at hne4
            · right; rfl
            · exfalso; rw [orderOf_pow, ha] at hne4; exact hne4 (by decide)
          by_cases hzH : z ∈ H
          · rcases hnon_gen z hzH (hcase1 z hz hzH) with rfl | rfl
            · exact Subgroup.one_mem _
            · exact Subgroup.subset_closure (by simp)
          · have hmem : y₁ * z⁻¹ ∈ H := OMA.CayleyLe10.index_two_mul_inv_mem hidx hy₁H hzH
            rcases hnon_gen (y₁ * z⁻¹) hmem (hno z hz hzH) with h1 | h2
            · have hzy : z = y₁ := by
                calc
                  z = (y₁ * z⁻¹)⁻¹ * y₁ := by group
                  _ = 1⁻¹ * y₁ := by rw [h1]
                  _ = y₁ := by simp
              rw [hzy]
              exact Subgroup.subset_closure (by simp)
            · have hzy : z = a ^ 2 * y₁ := by
                calc
                  z = (y₁ * z⁻¹)⁻¹ * y₁ := by group
                  _ = (a ^ 2)⁻¹ * y₁ := by rw [h2]
                  _ = a ^ 2 * y₁ := by rw [ha2_inv]
              rw [hzy]
              exact Subgroup.mul_mem _
                (Subgroup.subset_closure (by simp))
                (Subgroup.subset_closure (by simp))
        have htop : Subgroup.closure ({a ^ 2, y₁} : Set G) = ⊤ :=
          top_unique (hS ▸ (Subgroup.closure_le _).mpr hS_sub)
        exact hna (OMA.CayleyLe10.comm_of_closure_pair ha2_comm htop)
      · have hS_sub : S ⊆ Subgroup.zpowers y₁ := by
          intro z hz
          have hnon_gen : ∀ w ∈ H, orderOf w ≠ 5 → w = 1 := by
            intro w hw hne5
            obtain ⟨r, hr, rfl⟩ := OMA.CayleyLe10.mem_zpowers_exists_lt hmpos ha hw
            interval_cases r
            · simp
            · exfalso; simp [ha] at hne5
            · exfalso; rw [orderOf_pow, ha] at hne5; exact hne5 (by decide)
            · exfalso; rw [orderOf_pow, ha] at hne5; exact hne5 (by decide)
            · exfalso; rw [orderOf_pow, ha] at hne5; exact hne5 (by decide)
          by_cases hzH : z ∈ H
          · rw [hnon_gen z hzH (hcase1 z hz hzH)]
            exact Subgroup.one_mem _
          · have hmem : y₁ * z⁻¹ ∈ H := OMA.CayleyLe10.index_two_mul_inv_mem hidx hy₁H hzH
            have h1 := hnon_gen (y₁ * z⁻¹) hmem (hno z hz hzH)
            have hzy : z = y₁ := by
              calc
                z = (y₁ * z⁻¹)⁻¹ * y₁ := by group
                _ = 1⁻¹ * y₁ := by rw [h1]
                _ = y₁ := by simp
            rw [hzy]
            exact Subgroup.mem_zpowers y₁
        have htop : Subgroup.zpowers y₁ = ⊤ :=
          top_unique (hS ▸ (Subgroup.closure_le _).mpr hS_sub)
        apply hna
        intro u v
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top u)
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top v)
        rw [← zpow_add, ← zpow_add, add_comm]
    obtain ⟨y₂, hy₂S, hy₂H, hgord⟩ := hex_y₂
    exact OMA.CayleyLe10.hamiltonian_case2 hm hcard hy₁S hy₂S hy₁H
      (OMA.CayleyLe10.index_two_mul_inv_mem hidx hy₁H hy₂H) hgord
