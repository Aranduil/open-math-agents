import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @dchaplinsky
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404287 (three-path lifting argument)

/-!
# Three-port graphs and short lattice relations

For commuting shifts we use an integer lattice. If there are no squares
or 8-cycles then the 19 points of the hexagon of radius two have distinct
images. A 16-cycle in the lattice survives projection. This proves the
quantitative bound even at the small orders where a 16-cycle would not
be short enough.

For noncommuting shifts we adapt the lifting lemmas of the companion
two-rail reduction to the three cross matchings. The construction follows
Derek Blair's odd bi-Cayley argument.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph
open OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1 (cycleNext scaleBound)

lemma cyclicOrder {V : Type} {X : SimpleGraph V} {m : ℕ} [NeZero m] (hm : 1 < m)
    (v : Fin m → V) (inj : Function.Injective v)
    (edge : ∀ i, X.Adj (v i) (v (i+1))) : cycleGraph m ⊑ X := by
  refine ⟨⟨⟨v, ?_⟩, inj⟩⟩
  intro i j h
  rcases (cycleNext hm i j).mp h with rfl | rfl
  · exact (edge j).symm
  · exact edge i

/-- A list of lattice positions gives a simple cycle after projection.
The last step can use the displacement d. For any two positions on one
side it suffices to check a short nonzero difference modulo this relation. -/
lemma chart {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    (r : ℤ)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r) → F z ≠ 1)
    (d : ℤ × ℤ) (rel : F d = 1)
    {m : ℕ} [NeZero m] (hm : 1 < m) (W : Fin m → Bool × ℤ × ℤ)
    (edge : let port := fun z : ℤ × ℤ => (z = (0,0) ∨ z = (1,0) ∨ z = (0,1))
            ∀ i, let u := W i
                 let v := W (i+1)
                 let z := if u.1 then u.2-v.2 else v.2-u.2
                 u.1 ≠ v.1 ∧ (port z ∨ port (z+d) ∨ port (z-d)))
    (apart : let ok := fun z : ℤ × ℤ => (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r)
             ∀ i j, i ≠ j → (W i).1 = (W j).1 →
               let z := (W i).2 - (W j).2
               ok z ∨ ok (z+d) ∨ ok (z-d)) :
    cycleGraph m ⊑ X := by
  have plus (v) : F (v+d) = F v := by rw [add,rel,mul_one]
  have minus (v) : F (v-d) = F v := by simpa only [sub_add_cancel] using (plus (v-d)).symm
  have link (u v : ℤ × ℤ)
      (h : let port := fun z : ℤ × ℤ => (z = (0,0) ∨ z = (1,0) ∨ z = (0,1))
           port (v-u) ∨ port (v-u+d) ∨ port (v-u-d)) :
      X.Adj (false,F u) (true,F v) := by
    rcases h with h | h | h
    · exact edges u v h
    · rw [← plus v]
      exact edges u (v+d) (by rw [add_sub_right_comm]; exact h)
    · rw [← minus v]
      exact edges u (v-d) (by rw [sub_right_comm]; exact h)
  apply cyclicOrder hm (fun i => ((W i).1,F (W i).2))
  · intro i j h
    by_contra ne
    have e := congrArg Prod.fst h
    have c := congrArg Prod.snd h
    have hz : F ((W i).2 - (W j).2) = 1 := by
      apply mul_right_cancel (b := F (W j).2)
      rw [← add,sub_add_cancel,one_mul]
      exact c
    rcases apart i j ne e with a | a | a
    · exact small _ a hz
    · exact small _ a ((plus _).trans hz)
    · exact small _ a ((minus _).trans hz)
  · intro i
    have e := edge i
    generalize W i = u at e ⊢
    generalize W (i+1) = v at e ⊢
    obtain ⟨x,g⟩ := u
    obtain ⟨y,h⟩ := v
    cases x <;> cases y
    · exact (e.1 rfl).elim
    · exact link g h e.2
    · exact (link h g e.2).symm
    · exact (e.1 rfl).elim

lemma signed {G : Type} [Group G] (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (zero : F (0,0) = 1) (r : ℤ)
    (pos : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r) →
      (0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2)) → F z ≠ 1) :
    ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r) → F z ≠ 1 := by
  rintro ⟨x,y⟩ h he
  by_cases a : 0 < x ∨ x = 0 ∧ 0 < y
  · exact pos _ h a he
  have inv : F (-x,-y) = 1 := by
    have e := add (x,y) (-x,-y)
    rw [he,one_mul,show ((x,y) : ℤ × ℤ) + (-x,-y) = (0,0) by ext <;> simp,zero] at e
    exact e.symm
  simp only [ne_eq,Prod.mk.injEq,abs_le] at h
  refine pos _ ?_ ?_ inv <;> simp only [ne_eq,Prod.mk.injEq,abs_le] <;> omega

set_option maxHeartbeats 3200000 in
lemma exclude2 {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    (zero : F (0,0) = 1)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1+z.2| ≤ 1) → F z ≠ 1)
    (bad : ¬cycleGraph 4 ⊑ X) :
    ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 2 ∧ |z.2| ≤ 2 ∧ |z.1+z.2| ≤ 2) → F z ≠ 1 := by
  apply signed F add zero
  intro z h hp e
  by_cases easy : (z ≠ (0,0) ∧ |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1+z.2| ≤ 1)
  · exact small _ easy e
  have split : z = (0,2) ∨
      z = (1,-2) ∨
      z = (1,1) ∨
      z = (2,-1) ∨
      z = (2,-2) ∨
      z = (2,0) := by
    obtain ⟨x,y⟩ := z
    simp only [ne_eq,Prod.mk.injEq,abs_le] at h hp easy ⊢
    have low : 0 ≤ x := by omega
    have high : x ≤ 2 := by omega
    interval_cases x <;> norm_num at h hp easy ⊢ <;> omega
  apply bad
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chart F add edges 1 small (0,2) e (by decide)
      ![(false,0,0),(true,0,1),(false,0,1),(true,0,2)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (1,-2) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (1,1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (2,-1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (2,-2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,-1),(true,2,-1)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (2,0) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0)]
      (by decide) (by decide)

set_option maxHeartbeats 3200000 in
lemma exclude4 {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    (zero : F (0,0) = 1)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 2 ∧ |z.2| ≤ 2 ∧ |z.1+z.2| ≤ 2) → F z ≠ 1)
    (bad : ¬cycleGraph 8 ⊑ X) :
    ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 4 ∧ |z.2| ≤ 4 ∧ |z.1+z.2| ≤ 4) → F z ≠ 1 := by
  apply signed F add zero
  intro z h hp e
  by_cases easy : (z ≠ (0,0) ∧ |z.1| ≤ 2 ∧ |z.2| ≤ 2 ∧ |z.1+z.2| ≤ 2)
  · exact small _ easy e
  have split : z = (0,3) ∨
      z = (0,4) ∨
      z = (1,-3) ∨
      z = (1,-4) ∨
      z = (1,2) ∨
      z = (1,3) ∨
      z = (2,-3) ∨
      z = (2,-4) ∨
      z = (2,1) ∨
      z = (2,2) ∨
      z = (3,-1) ∨
      z = (3,-2) ∨
      z = (3,-3) ∨
      z = (3,-4) ∨
      z = (3,0) ∨
      z = (3,1) ∨
      z = (4,-1) ∨
      z = (4,-2) ∨
      z = (4,-3) ∨
      z = (4,-4) ∨
      z = (4,0) := by
    obtain ⟨x,y⟩ := z
    simp only [ne_eq,Prod.mk.injEq,abs_le] at h hp easy ⊢
    have low : 0 ≤ x := by omega
    have high : x ≤ 4 := by omega
    interval_cases x <;> norm_num at h hp easy ⊢ <;> omega
  apply bad
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chart F add edges 2 small (0,3) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,1,2),(false,0,2),(true,0,3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (0,4) e (by decide)
      ![(false,0,0),(true,0,1),(false,0,1),(true,0,2),(false,0,2),(true,0,3),(false,0,3),(true,0,4)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,-3) e (by decide)
      ![(false,0,0),(true,0,0),(false,-1,0),(true,-1,0),(false,-1,-1),(true,0,-1),(false,0,-2),(true,1,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,-4) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,0,-1),(false,0,-2),(true,0,-2),(false,0,-3),(true,1,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,2,1),(false,1,1),(true,1,2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,3) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,1,2),(false,1,2),(true,1,3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,-3) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,0,-1),(false,0,-2),(true,1,-2),(false,1,-2),(true,2,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,-4) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,0,-1),(false,0,-2),(true,1,-2),(false,1,-3),(true,2,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,1,2),(false,1,2),(true,2,2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,2,1),(false,2,1),(true,2,2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,2,1),(false,2,0),(true,3,0)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-2) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1),(false,1,-1),(true,2,-1),(false,2,-1),(true,3,-1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-3) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1),(false,1,-1),(true,2,-1),(false,2,-2),(true,3,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-4) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1),(false,1,-2),(true,2,-2),(false,2,-3),(true,3,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,0) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,2,1),(false,2,1),(true,3,1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,0),(true,3,1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,0),(true,4,0)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,-1),(true,4,-1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-3) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,-1),(true,3,-1),(false,3,-2),(true,4,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-4) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,-1),(true,2,-1),(false,2,-2),(true,3,-2),(false,3,-3),(true,4,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,0) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,0),(true,4,0)]
      (by decide) (by decide)

set_option maxHeartbeats 1500000 in
/-- If the two smaller cycles are absent, all nineteen positions of
the hexagon of radius two survive. The bound is attained modulo 19. -/
theorem nineteen {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    [Fintype G] (zero : F (0,0) = 1)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 4 ∧ |z.2| ≤ 4 ∧ |z.1+z.2| ≤ 4) → F z ≠ 1) :
    19 ≤ Nat.card G ∧ cycleGraph 16 ⊑ X := by
  let S : Fin 19 → ℤ × ℤ :=
    ![(-2,0),(-2,1),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),
      (0,-1),(0,0),(0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(2,-2),(2,-1),(2,0)]
  have ok : ∀ i j, i ≠ j → let z := S i - S j
    (z ≠ (0,0) ∧ |z.1| ≤ 4 ∧ |z.2| ≤ 4 ∧ |z.1+z.2| ≤ 4) := by decide
  have inj : Function.Injective (fun i => F (S i)) := by
    intro i j h
    by_contra he
    apply small _ (ok i j he)
    apply mul_right_cancel (b := F (S j))
    rw [← add,sub_add_cancel,one_mul]
    exact h
  constructor
  · simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      Fintype.card_le_of_injective _ inj
  · exact chart F add edges 4 small (0,0) zero (by decide)
      ![(false,0,0),(true,0,0),(false,-1,0),(true,-1,0),(false,-2,0),(true,-2,0),(false,-3,0),(true,-3,1),(false,-3,1),(true,-2,1),(false,-2,1),(true,-2,2),(false,-2,2),(true,-1,2),(false,-1,1),(true,0,1)]
      (by decide) (by decide)

theorem gap {G : Type} [Group G] [Fintype G] {a b : G} {X : SimpleGraph (Bool × G)}
    (ha : a ≠ 1) (hb : b ≠ 1) (ne : a ≠ b) (hc : Commute a b)
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (n4 : ¬cycleGraph 4 ⊑ X) (n8 : ¬cycleGraph 8 ⊑ X) :
    19 ≤ Nat.card G ∧ cycleGraph 16 ⊑ X := by
  let F := fun z : ℤ × ℤ => a ^ z.1 * b ^ z.2
  have zero : F (0,0) = 1 := by simp [F]
  have add (u v) : F (u+v) = F u * F v := by
    simp only [F,Prod.fst_add,Prod.snd_add,zpow_add]
    rw [mul_assoc, ← mul_assoc (a^v.1), ((hc.zpow_left v.1).zpow_right u.2).eq]
    simp only [mul_assoc]
  have edge (u v : ℤ × ℤ) (e : v-u = (0,0) ∨ v-u = (1,0) ∨ v-u = (0,1)) :
      X.Adj (false,F u) (true,F v) := by
    rw [hx,fromRel_adj]
    refine ⟨by simp,Or.inl ⟨rfl,rfl,?_⟩⟩
    change F v = F u ∨ F v = a * F u ∨ F v = b * F u
    have eq : F v = F (v-u)*F u := by rw [← add,sub_add_cancel]
    rcases e with e | e | e <;> rw [eq,e] <;> simp [F]
  have one : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1+z.2| ≤ 1) → F z ≠ 1 := by
    apply signed F add zero
    intro z h p
    have split : z = (0,1) ∨ z = (1,0) ∨ z = (1,-1) := by
      obtain ⟨x,y⟩ := z
      simp only [ne_eq,Prod.mk.injEq,abs_le] at h p ⊢
      omega
    rcases split with rfl | rfl | rfl <;> simp [F,ha,hb,mul_inv_eq_one,ne]
  have two := exclude2 F add edge zero one n4
  exact nineteen F add edge zero (exclude4 F add edge zero two n8)

theorem smallBound {G : Type} [Group G] [Fintype G] {a b : G} {X : SimpleGraph (Bool × G)}
    (odd : Odd (Nat.card G)) (ha : a ≠ 1) (hb : b ≠ 1) (ne : a ≠ b) (hc : Commute a b)
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2)))) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ 5 ^ k ≤ 5 * Nat.card G ^ 2 ∧ cycleGraph (2 ^ k) ⊑ X := by
  have large (n : ℕ) (h : cycleGraph n ⊑ X) : n ≤ 2 * Nat.card G := by
    obtain ⟨C⟩ := h
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
      using Fintype.card_le_of_injective C C.injective
  by_cases h : cycleGraph 4 ⊑ X
  · have size : 3 ≤ Nat.card G := by
      let F : Fin 3 → G := ![1,a,b]
      have inj : Function.Injective F := by
        intro i j e
        fin_cases i <;> fin_cases j <;> simp [F,ha,ha.symm,hb,hb.symm,ne,ne.symm] at e ⊢
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Fintype.card_le_of_injective F inj
    exact ⟨2,le_rfl,by decide,by nlinarith,h⟩
  by_cases g : cycleGraph 8 ⊑ X
  · have size := large 8 g
    obtain ⟨s,hs⟩ := odd
    have fifth : 5 ≤ Nat.card G := by omega
    exact ⟨3,by decide,by decide,by nlinarith,g⟩
  obtain ⟨size,c⟩ := gap ha hb ne hc hx h g
  exact ⟨4,by decide,by decide,by nlinarith,c⟩

lemma liftSequence {V U : Type} {X : SimpleGraph V} {Y : SimpleGraph U}
    (π : V → U) (loc : ∀ u v, Y.Adj (π u) v → ∃ w, X.Adj u w ∧ π w = v)
    {m : ℕ} (W : ℕ → U) (edge : ∀ i < m, Y.Adj (W i) (W (i+1)))
    (s : V) (hs : π s = W 0) :
    ∃ P : ℕ → V, P 0 = s ∧ (∀ i ≤ m, π (P i) = W i) ∧
      ∀ i < m, X.Adj (P i) (P (i+1)) := by
  classical
  have next (u : V) (v : U) : ∃ w, Y.Adj (π u) v → X.Adj u w ∧ π w = v := by
    by_cases h : Y.Adj (π u) v
    · obtain ⟨w, hw⟩ := loc u v h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨u, fun e => (h e).elim⟩
  choose F hf using next
  let P : ℕ → V := Nat.rec s (fun i z => F z (W (i+1)))
  have proj (i : ℕ) (hi : i ≤ m) : π (P i) = W i := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      have e := edge i hi
      rw [← ih (by omega)] at e
      exact (hf _ _ e).2
  refine ⟨P, rfl, proj, ?_⟩
  intro i hi
  have e := edge i hi
  rw [← proj i hi.le] at e
  exact (hf _ _ e).1

lemma localHaar {G A : Type} [Group G] [Group A] (a b : G) (f : G →* A)
    {X : SimpleGraph (Bool × G)} {Z : SimpleGraph (Bool × A)}
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (hz : Z = (SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))))
    (u : Bool × G) (v : Bool × A) (h : Z.Adj (u.1, f u.2) v) :
    ∃ w, X.Adj u w ∧ (w.1, f w.2) = v := by
  rw [hz,fromRel_adj] at h
  rw [hx]
  have front (s : u.1 = false) (t : v.1 = true) (g)
      (step : g = u.2 ∨ g = a*u.2 ∨ g = b*u.2) (e : f g = v.2) :
      ∃ w, (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))).Adj u w ∧ (w.1, f w.2) = v := by
    refine ⟨(true,g),⟨?_,Or.inl ⟨s,rfl,step⟩⟩,Prod.ext t.symm e⟩
    intro eq
    exact Bool.false_ne_true (s.symm.trans (congrArg Prod.fst eq))
  have back (s : v.1 = false) (t : u.1 = true) (g)
      (step : u.2 = g ∨ u.2 = a*g ∨ u.2 = b*g) (e : f g = v.2) :
      ∃ w, (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))).Adj u w ∧ (w.1, f w.2) = v := by
    refine ⟨(false,g),⟨?_,Or.inr ⟨rfl,t,step⟩⟩,Prod.ext s.symm e⟩
    intro eq
    exact Bool.false_ne_true (t.symm.trans (congrArg Prod.fst eq)).symm
  dsimp only at h
  rcases h.2 with ⟨s,t,e | e | e⟩ | ⟨s,t,e | e | e⟩
  · exact front s t _ (Or.inl rfl) e.symm
  · exact front s t _ (Or.inr (Or.inl rfl)) ((map_mul f _ _).trans e.symm)
  · exact front s t _ (Or.inr (Or.inr rfl)) ((map_mul f _ _).trans e.symm)
  · exact back s t _ (Or.inl rfl) e
  · exact back s t (a⁻¹*u.2) (Or.inr (Or.inl (mul_inv_cancel_left _ _).symm))
      (by rw [map_mul,map_inv,e,inv_mul_cancel_left])
  · exact back s t (b⁻¹*u.2) (Or.inr (Or.inr (mul_inv_cancel_left _ _).symm))
      (by rw [map_mul,map_inv,e,inv_mul_cancel_left])

lemma translateHaar {G : Type} [Group G] {a b : G} {X : SimpleGraph (Bool × G)}
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (u v : Bool × G) (g : G) (h : X.Adj u v) :
    X.Adj (u.1, u.2*g) (v.1, v.2*g) := by
  rw [hx, fromRel_adj] at h ⊢
  refine ⟨fun e => h.1 (Prod.ext (by
    have he := congrArg Prod.fst e
    exact he) (by
    have he := congrArg Prod.snd e
    exact mul_right_cancel he)), ?_⟩
  have shift (x y : G) (s : y = x ∨ y = a*x ∨ y = b*x) :
      y*g = x*g ∨ y*g = a*(x*g) ∨ y*g = b*(x*g) := by
    rcases s with rfl | rfl | rfl <;> simp only [mul_assoc] <;> tauto
  rcases h.2 with ⟨s,t,e⟩ | ⟨s,t,e⟩
  · exact Or.inl ⟨s,t,shift _ _ e⟩
  · exact Or.inr ⟨s,t,shift _ _ e⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d5987ffc13c396492d361c681c2abc9e36599fa/proofs/mo-209953.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R2.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean#L55-L66 (via LTS Wiki)
theorem card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} (hK : K ≠ ⊥) :
    Nat.card (G ⧸ K) < Nat.card G := by
  have h_eq : Nat.card (G ⧸ K) * Nat.card K = Nat.card G :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup K).symm
  have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK
  have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
  calc
    Nat.card (G ⧸ K) = Nat.card (G ⧸ K) * 1 := (mul_one _).symm
    _ < Nat.card (G ⧸ K) * Nat.card K :=
      (Nat.mul_lt_mul_left hQ_pos).mpr hK_gt
    _ = Nat.card G := h_eq

/-- Choose a quotient of least cardinality retaining noncommuting marks.
Every nontrivial normal subgroup must contain the marked commutator. -/
theorem minimal {G : Type} [Group G] [Fintype G] {a b : G} (nc : ¬ Commute a b) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : G →* Q),
      Function.Surjective p ∧ ¬ Commute (p a) (p b) ∧
      ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → p a * p b * (p a)⁻¹ * (p b)⁻¹ ∈ N := by
  classical
  let Good := fun n : ℕ => ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : G →* Q),
    Function.Surjective p ∧ ¬ Commute (p a) (p b) ∧ Nat.card Q = n
  have someQ : ∃ n, Good n :=
    ⟨_,G,inferInstance,inferInstance,MonoidHom.id _,Function.surjective_id,nc,rfl⟩
  obtain ⟨Q,gq,fq,p,hp,hn,size⟩ := Nat.find_spec someQ
  refine ⟨Q,gq,fq,p,hp,hn,?_⟩
  intro N hN h
  let q := QuotientGroup.mk' N
  have comm : Commute (q (p a)) (q (p b)) := by
    by_contra ht
    have least := Nat.find_min' someQ (show Good (Nat.card (Q ⧸ N)) from
      ⟨Q ⧸ N,inferInstance,inferInstance,q.comp p,(QuotientGroup.mk'_surjective N).comp hp,ht,rfl⟩)
    exact (card_quotient_lt_of_ne_bot h).not_ge (size.le.trans least)
  apply (QuotientGroup.eq_one_iff _).mp
  change q (p a * p b * (p a)⁻¹ * (p b)⁻¹) = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,comm.eq,mul_inv_cancel_right,mul_inv_cancel]

lemma closePath {V : Type} {X : SimpleGraph V} {m : ℕ} (hm : 1 < m) (P : ℕ → V)
    (step : ∀ i < m, X.Adj (P i) (P (i+1))) (back : P m = P 0)
    (inj : ∀ i < m, ∀ j < m, P i = P j → i = j) : cycleGraph m ⊑ X := by
  let : NeZero m := ⟨by omega⟩
  apply cyclicOrder hm (fun i => P i.val)
  · intro i j h
    exact Fin.ext (inj i i.isLt j j.isLt h)
  intro i
  have one : (1 : Fin m).val = 1 := (Fin.val_one' m).trans (Nat.mod_eq_of_lt hm)
  change X.Adj (P i.val) (P (i+1).val)
  rw [Fin.val_add, one]
  have e := step _ i.isLt
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    exact e
  · have he : i.val + 1 = m := by omega
    rw [he,Nat.mod_self]
    rwa [he,back] at e

lemma twoArms {V : Type} {X : SimpleGraph V} {m : ℕ} (hm : 1 < m)
    (P Q : ℕ → V) (p : ∀ i < m, X.Adj (P i) (P (i+1)))
    (q : ∀ i < m, X.Adj (Q i) (Q (i+1)))
    (hs : P 0 = Q 0) (ht : P m = Q m)
    (pi : ∀ i < m, ∀ j < m, P i = P j → i = j)
    (qi : ∀ i, 0 < i → i ≤ m → ∀ j, 0 < j → j ≤ m → Q i = Q j → i = j)
    (disj : ∀ i < m, ∀ j, 0 < j → j ≤ m → P i ≠ Q j) :
    cycleGraph (m*2) ⊑ X := by
  let W := fun i => if i < m then P i else Q (m*2-i)
  have left (i) (hi : i ≤ m) : W i = P i := by
    rcases hi.eq_or_lt with rfl | h
    · simp [W,ht,show i*2-i = i by omega]
    · simp [W,h]
  have right (i) (hi : m ≤ i) : W i = Q (m*2-i) := if_neg hi.not_gt
  apply closePath (by omega) W
  · intro i hi
    by_cases h : i < m
    · rw [left i h.le,left (i+1) h]
      exact p i h
    · rw [right i (by omega),right (i+1) (by omega)]
      have e := q (m*2-(i+1)) (by omega)
      rw [show m*2-(i+1)+1 = m*2-i by omega] at e
      exact e.symm
  · rw [right _ (by omega),left 0 (by omega),Nat.sub_self,hs]
  · intro i hi j hj h
    by_cases a : i < m <;> by_cases b : j < m
    · rw [left i a.le,left j b.le] at h
      exact pi _ a _ b h
    · rw [left i a.le,right j (by omega)] at h
      exact (disj _ a _ (by omega) (by omega) h).elim
    · rw [right i (by omega),left j b.le] at h
      exact (disj _ b _ (by omega) (by omega) h.symm).elim
    · rw [right i (by omega),right j (by omega)] at h
      have := qi _ (by omega) (by omega) _ (by omega) (by omega) h
      omega

/-- The two orientations of a path need not be chosen compatibly. Every
interior point determines the undirected edge and its original index. -/
theorem assemble {V U I : Type} {X : SimpleGraph V} {Y : SimpleGraph U} {m : ℕ}
    (F : U → V) (s t : I → U) (Z : I → ℕ → V)
    (edges : ∀ u v, Y.Adj u v → ∃ e, (u = s e ∧ v = t e) ∨ (u = t e ∧ v = s e))
    (inj : Function.Injective F)
    (left : ∀ e, Z e 0 = F (s e)) (right : ∀ e, Z e m = F (t e))
    (step : ∀ e i, i < m → X.Adj (Z e i) (Z e (i+1)))
    (avoid : ∀ e i, 0 < i → i < m → ∀ u, Z e i ≠ F u)
    (unique : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      Z e i = Z d j → e = d ∧ i = j) :
    ∃ P : U → U → ℕ → V,
      (∀ u v, Y.Adj u v → ∀ i < m, X.Adj (P u v i) (P u v (i+1))) ∧
      (∀ u v w, Y.Adj u v → Y.Adj v w → P u v m = P v w 0) ∧
      (∀ u v w z, Y.Adj u v → Y.Adj w z → ∀ i < m, ∀ j < m,
        P u v i = P w z j → (u = w ∧ i = j) ∨ (u = z ∧ v = w)) := by
  classical
  have pick (u v : U) : ∃ P : ℕ → V, Y.Adj u v →
      P 0 = F u ∧ P m = F v ∧ (∀ i < m, X.Adj (P i) (P (i+1))) ∧
        ∀ i, 0 < i → i < m → ∃ e k, 0 < k ∧ k < m ∧ P i = Z e k ∧
          ((u = s e ∧ v = t e ∧ k = i) ∨ (u = t e ∧ v = s e ∧ k = m-i)) := by
    by_cases h : Y.Adj u v
    · obtain ⟨e,he⟩ := edges u v h
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨Z e, fun _ => ⟨left e,right e,step e,fun i hi hi' =>
          ⟨e,i,hi,hi',rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩⟩⟩
      · refine ⟨fun i => Z e (m-i), fun _ => ⟨right e, by simp [left], ?_, ?_⟩⟩
        · intro i hi
          have r := step e (m-(i+1)) (by omega)
          rw [show m-(i+1)+1 = m-i by omega] at r
          exact r.symm
        · exact fun i hi hi' => ⟨e,m-i,by omega,by omega,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨fun _ => F u,fun a => (h a).elim⟩
  choose P hP using pick
  refine ⟨P, fun u v h => (hP u v h).2.2.1, fun u v w h h' =>
    (hP u v h).2.1.trans (hP v w h').1.symm, ?_⟩
  intro u v w z huv hwz i hi j hj h
  obtain ⟨start,_,_,one⟩ := hP u v huv
  obtain ⟨start',_,_,two⟩ := hP w z hwz
  by_cases a : i = 0
  · subst i
    rw [start] at h
    by_cases b : j = 0
    · subst j
      rw [start'] at h
      exact Or.inl ⟨inj h,rfl⟩
    obtain ⟨e,k,lo,up,eq,_⟩ := two j (by omega) hj
    exact (avoid e k lo up u (eq.symm.trans h.symm)).elim
  obtain ⟨e,k,lo,up,eq,dir⟩ := one i (by omega) hi
  by_cases b : j = 0
  · subst j
    rw [start'] at h
    exact (avoid e k lo up w (eq.symm.trans h)).elim
  obtain ⟨d,r,lo',up',eq',dir'⟩ := two j (by omega) hj
  rw [eq,eq'] at h
  obtain ⟨rfl,rfl⟩ := unique _ _ lo up _ _ lo' up' h
  rcases dir with ⟨rfl,rfl,hk⟩ | ⟨rfl,rfl,hk⟩ <;>
    rcases dir' with ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,by omega⟩

lemma countPositions {A : Type} [Fintype A] {m : ℕ} (hm : 1 < m)
    (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A) (hu : Function.Injective U)
    (away : ∀ e i, 0 < i → i < m → ∀ c, W e i ≠ U c)
    (sep : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      W e i = W d j → e = d ∧ i = j) :
    3 * m ≤ 2 * Nat.card A + 1 := by
  let F : Bool ⊕ Fin 3 × Fin (m-1) → Bool × A :=
    Sum.elim U (fun p => W p.1 (p.2.val+1))
  have inj : Function.Injective F := by
    rintro (a | ⟨e,i⟩) (b | ⟨d,j⟩) h
    · exact congrArg Sum.inl (hu h)
    · exact (away d (j.val+1) (by omega) (by omega) a h.symm).elim
    · exact (away e (i.val+1) (by omega) (by omega) b h).elim
    · obtain ⟨rfl,he⟩ := sep e (i.val+1) (by omega) (by omega) d (j.val+1)
        (by omega) (by omega) h
      have hh : i = j := Fin.ext (by omega)
      rw [hh]
  have size := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at size
  rw [Nat.card_eq_fintype_card]
  omega

/-- Normalize the branch labels by using the first lift itself to choose
the representative at the second branch. This makes its displacement one. -/
theorem raiseThree {G A : Type} [Group G] [Group A] {X : SimpleGraph (Bool × G)}
    {Z : SimpleGraph (Bool × A)} {m : ℕ} (f : G →* A) (hf : Function.Surjective f)
    (π : Bool × G → Bool × A) (hπ : ∀ p, π p = (p.1, f p.2))
    (R : Bool × G → G → Bool × G)
    (hr : ∀ p g, R p g = (p.1, p.2*g))
    (loc : ∀ u v, Z.Adj (π u) v → ∃ w, X.Adj u w ∧ π w = v)
    (s t : Fin 3 → Bool) (hs : s 0 = false) (ht : t 0 = true)
    (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A)
    (ini : ∀ e, W e 0 = U (s e)) (fin : ∀ e, W e m = U (t e))
    (edge : ∀ e i, i < m → Z.Adj (W e i) (W e (i+1))) :
    ∃ (D : Fin 3 → G) (L : Bool → Bool × G) (P : Fin 3 → ℕ → Bool × G),
      D 0 = 1 ∧ (∀ e, f (D e) = 1) ∧ (∀ c, π (L c) = U c) ∧
      (∀ e, P e 0 = L (s e)) ∧ (∀ e, P e m = R (L (t e)) (D e)) ∧
      (∀ e i, i ≤ m → π (P e i) = W e i) ∧
      (∀ e i, i < m → X.Adj (P e i) (P e (i+1))) := by
  obtain ⟨g,hg⟩ := hf (U false).2
  let u := ((U false).1,g)
  have he : π u = W 0 0 := by rw [hπ,ini,hs]; exact Prod.ext rfl hg
  obtain ⟨C,c0,cp,ce⟩ := liftSequence π loc _ (edge 0) u he
  let L : Bool → Bool × G := fun c => if c then C m else u
  have rep (c) : π (L c) = U c := by
    cases c
    · exact he.trans ((ini 0).trans (congrArg U hs))
    · exact (cp m le_rfl).trans ((fin 0).trans (congrArg U ht))
  have arms (e) : ∃ P : ℕ → Bool × G, P 0 = L (s e) ∧ P m = (if e = 0 then L true else P m) ∧
      (∀ i ≤ m, π (P i) = W e i) ∧ ∀ i < m, X.Adj (P i) (P (i+1)) := by
    by_cases h : e = 0
    · subst e
      exact ⟨C,by rw [hs,c0]; rfl,by rw [if_pos rfl]; rfl,cp,ce⟩
    obtain ⟨P,p0,pp,pe⟩ := liftSequence π loc _ (edge e) (L (s e)) ((rep _).trans (ini e).symm)
    exact ⟨P,p0,(if_neg h).symm,pp,pe⟩
  choose P hP using arms
  let D := fun e => (L (t e)).2⁻¹ * (P e m).2
  have same (e) : π (P e m) = π (L (t e)) :=
    ((hP e).2.2.1 m le_rfl).trans ((fin e).trans (rep _).symm)
  refine ⟨D,L,P,?_,?_,rep,fun e => (hP e).1,?_,fun e => (hP e).2.2.1,fun e => (hP e).2.2.2⟩
  · have eq := (hP 0).2.1
    rw [if_pos rfl] at eq
    simp [D,ht,eq]
  · intro e
    have eq := same e
    rw [hπ,hπ] at eq
    have ev : f (P e m).2 = f (L (t e)).2 := congrArg Prod.snd eq
    simp [D,ev]
  · intro e
    have eq := same e
    rw [hπ,hπ] at eq
    rw [hr]
    exact Prod.ext (by have a := congrArg Prod.fst eq; exact a)
      (mul_inv_cancel_left _ _).symm

/-- A trivial loop or two coinciding arms give a cycle immediately.
The tests for degeneracy only involve the two remaining displacements. -/
theorem degenerate {G A : Type} [Group G] {X : SimpleGraph (Bool × G)}
    {m : ℕ} (hm : 1 < m) (π : Bool × G → Bool × A)
    (R : Bool × G → G → Bool × G)
    (hr : ∀ p g, R p g = (p.1, p.2*g))
    (θ : Bool) (s t : Fin 3 → Bool) (hs : s = ![false,false,!θ]) (ht : t = ![true,θ,true])
    (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A) (hu : Function.Injective U)
    (away : ∀ e i, 0 < i → i < m → ∀ c, W e i ≠ U c)
    (sep : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      W e i = W d j → e = d ∧ i = j)
    (ini : ∀ e, W e 0 = U (s e)) (fin : ∀ e, W e m = U (t e))
    (D : Fin 3 → G) (L : Bool → Bool × G) (P : Fin 3 → ℕ → Bool × G)
    (start : ∀ e, P e 0 = L (s e)) (last : ∀ e, P e m = R (L (t e)) (D e))
    (proj : ∀ e i, i ≤ m → π (P e i) = W e i)
    (step : ∀ e i, i < m → X.Adj (P e i) (P e (i+1))) (d0 : D 0 = 1) :
    ((θ = false ∧ cycleGraph m ⊑ X) ∨ cycleGraph (m*2) ⊑ X) ∨
      (D 1 ≠ 1 ∧ D 2 ≠ 1 ∧ (θ = true → D 1 ≠ D 2)) := by
  have cmp (e i) (hi : i ≤ m) (d j) (hj : j ≤ m) (h : P e i = P d j) :
      W e i = W d j :=
    (proj _ _ hi).symm.trans ((congrArg π h).trans (proj _ _ hj))
  have distinct (e i) (li : 0 < i) (hi : i < m) (d j) (hj : j ≤ m)
      (h : P e i = P d j) : e = d ∧ i = j := by
    have eq := cmp _ _ hi.le _ _ hj h
    by_cases h0 : j = 0
    · subst j
      rw [ini] at eq
      exact (away _ _ li hi _ eq).elim
    by_cases h1 : j = m
    · subst j
      rw [fin] at eq
      exact (away _ _ li hi _ eq).elim
    exact sep _ _ li hi _ _ (by omega) (by omega) eq
  have pinj (e i) (hi : i < m) (j) (hj : j < m) (h : P e i = P e j) : i = j := by
    by_cases a : 0 < i
    · exact (distinct _ _ a hi _ _ hj.le h).2
    by_cases b : 0 < j
    · exact (distinct _ _ b hj _ _ hi.le h.symm).2.symm
    omega
  have qinj (e i) (li : 0 < i) (hi : i ≤ m) (j) (lj : 0 < j) (hj : j ≤ m)
      (h : P e i = P e j) : i = j := by
    by_cases a : i < m
    · exact (distinct _ _ li a _ _ hj h).2
    by_cases b : j < m
    · exact (distinct _ _ lj b _ _ hi h.symm).2.symm
    omega
  have loop (e) (st : s e = t e) (h : D e = 1) : cycleGraph m ⊑ X := by
    refine closePath hm _ (step e) ?_ (pinj e)
    rw [start,last,hr,h,mul_one,st]
  have parallel (e d) (ne : e ≠ d) (a : θ = true) (h : D e = D d) :
      cycleGraph (m*2) ⊑ X := by
    have b (j) : s j = false := by rw [hs,a]; fin_cases j <;> rfl
    have c (j) : t j = true := by rw [ht,a]; fin_cases j <;> rfl
    refine twoArms hm _ _ (step e) (step d) ?_ ?_ (pinj e) (qinj d) ?_
    · rw [start,start,b,b]
    · rw [last,last,c,c,h]
    · intro i hi j lj hj hij
      by_cases x : 0 < i
      · exact ne (distinct _ _ x hi _ _ hj hij).1
      by_cases y : j < m
      · exact ne (distinct _ _ lj y _ _ hi.le hij.symm).1.symm
      have eq := cmp _ _ hi.le _ _ hj hij
      rw [show i = 0 by omega,show j = m by omega,ini,fin,b,c] at eq
      exact Bool.false_ne_true (hu eq)
  by_cases a : θ = true
  · by_cases h : D 1 = 1
    · exact Or.inl (Or.inr (parallel 1 0 (by decide) a (h.trans d0.symm)))
    by_cases h' : D 2 = 1
    · exact Or.inl (Or.inr (parallel 2 0 (by decide) a (h'.trans d0.symm)))
    by_cases b : D 1 = D 2
    · exact Or.inl (Or.inr (parallel 1 2 (by decide) a b))
    exact Or.inr ⟨h,h',fun _ => b⟩
  have b : θ = false := by cases θ; rfl; exact (a rfl).elim
  by_cases h : D 1 = 1
  · exact Or.inl (Or.inl ⟨b,loop 1 (by rw [hs,ht,b]; rfl) h⟩)
  by_cases h' : D 2 = 1
  · exact Or.inl (Or.inl ⟨b,loop 2 (by rw [hs,ht,b]; rfl) h'⟩)
  exact Or.inr ⟨h,h',fun k => (a k).elim⟩

lemma compressed {B : Type} [Group B] (θ : Bool) (s t : Fin 3 → Bool) (hs : s = ![false,false,!θ]) (ht : t = ![true,θ,true])
    (x y : B) (d : Fin 3 → B) (d0 : d 0 = 1) (dx : d 1 = x) (dy : d 2 = y)
    (diff : θ = true → x ≠ y) :
    ∃ Y : SimpleGraph (Bool × B),
      ((x ≠ y ∧ Y = (SimpleGraph.fromRel (fun u v : Bool × B =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x * u.2 ∨ v.2 = y * u.2)))) ∨
       Y = (SimpleGraph.fromRel (fun u v : Bool × B =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then y else x) * u.2)))) ∧
      ∀ u v, Y.Adj u v → ∃ p : Fin 3 × B,
        (u = (s p.1,p.2) ∧ v = (t p.1,d p.1*p.2)) ∨
        (u = (t p.1,d p.1*p.2) ∧ v = (s p.1,p.2)) := by
  let T := fun u v : Bool × B =>
    ∃ p : Fin 3 × B, u = (s p.1,p.2) ∧ v = (t p.1,d p.1*p.2)
  let r := fun u v : Bool × B =>
    if θ then
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x*u.2 ∨ v.2 = y*u.2)
    else
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then y else x)*u.2)
  have orient (u v) (h : r u v) : T u v := by
    have port (e) (a : u.1 = s e) (b : v.1 = t e) (c : v.2 = d e*u.2) : T u v :=
      ⟨(e,u.2),Prod.ext a rfl,Prod.ext b c⟩
    cases a : θ
    · simp only [r,a,Bool.false_eq_true,if_false] at h
      rcases h with ⟨i,j,k⟩ | ⟨i,k⟩
      · exact port 0 (by rw [hs,i]; rfl) (by rw [ht,j]; rfl) (by rwa [d0,one_mul])
      cases b : u.1
      · apply port 1
        · rw [hs,b]; rfl
        · rw [ht,← i,b,a]; rfl
        · simpa only [b,Bool.false_eq_true,if_false,dx] using k
      · apply port 2
        · rw [hs,b,a]; rfl
        · rw [ht,← i,b]; rfl
        · simpa only [b,if_true,dy] using k
    · simp only [r,a,if_true] at h
      obtain ⟨i,j,k⟩ := h
      rcases k with k | k | k
      · exact port 0 (by rw [hs,i]; rfl) (by rw [ht,j]; rfl) (by rwa [d0,one_mul])
      · exact port 1 (by rw [hs,i]; rfl) (by rw [ht,j,a]; rfl) (by rwa [dx])
      · exact port 2 (by rw [hs,i,a]; rfl) (by rw [ht,j]; rfl) (by rwa [dy])
  refine ⟨fromRel r,?_,?_⟩
  · cases a : θ
    · right
      simp only [r,a,Bool.false_eq_true,if_false]
    · left
      exact ⟨diff a,by simp only [r,a,if_true]⟩
  intro u v h
  rcases (fromRel_adj r u v).mp h with ⟨_,h | h⟩
  · obtain ⟨p,hp⟩ := orient _ _ h
    exact ⟨p,Or.inl hp⟩
  · obtain ⟨p,hp⟩ := orient _ _ h
    exact ⟨p,Or.inr hp.symm⟩

theorem realize {G A : Type} [Group G] [Group A] {X : SimpleGraph (Bool × G)}
    {m : ℕ} (a b : G) (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (f : G →* A) (π : Bool × G → Bool × A) (hπ : ∀ p, π p = (p.1, f p.2))
    (R : Bool × G → G → Bool × G)
    (hr : ∀ p g, R p g = (p.1, p.2*g))
    (s t : Fin 3 → Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A) (hu : Function.Injective U)
    (away : ∀ e i, 0 < i → i < m → ∀ c, W e i ≠ U c)
    (sep : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      W e i = W d j → e = d ∧ i = j)
    (D : Fin 3 → G) (L : Bool → Bool × G) (P : Fin 3 → ℕ → Bool × G)
    (hL : ∀ c, π (L c) = U c)
    (start : ∀ e, P e 0 = L (s e)) (last : ∀ e, P e m = R (L (t e)) (D e))
    (proj : ∀ e i, i ≤ m → π (P e i) = W e i)
    (step : ∀ e i, i < m → X.Adj (P e i) (P e (i+1)))
    (B : Subgroup G) (ker : B ≤ f.ker) (d : Fin 3 → B) (hd : ∀ e, (d e : G) = D e)
    (Y : SimpleGraph (Bool × B)) (edge : ∀ u v, Y.Adj u v → ∃ p : Fin 3 × B,
        (u = (s p.1,p.2) ∧ v = (t p.1,d p.1*p.2)) ∨
        (u = (t p.1,d p.1*p.2) ∧ v = (s p.1,p.2))) :
    ∃ P : (Bool × B) → (Bool × B) → ℕ → (Bool × G),
      (∀ u v, Y.Adj u v → ∀ i < m, X.Adj (P u v i) (P u v (i+1))) ∧
      (∀ u v w, Y.Adj u v → Y.Adj v w → P u v (m) = P v w 0) ∧
      (∀ u v w z, Y.Adj u v → Y.Adj w z → ∀ i < m, ∀ j < m,
        P u v i = P w z j → (u = w ∧ i = j) ∨ (u = z ∧ v = w)) := by
  let F : Bool × B → Bool × G := fun u => R (L u.1) u.2
  let Z : Fin 3 × B → ℕ → Bool × G := fun p i => R (P p.1 i) p.2
  have act (v) (g : B) : π (R v g) = π v := by
    have hg : f g = 1 := ker g.2
    rw [hr,hπ,hπ]
    simp only [map_mul,hg,mul_one]
  have free (v) (g h : B) (eq : R v g = R v h) : g = h := by
    rw [hr,hr] at eq
    have e := congrArg Prod.snd eq
    exact Subtype.ext (mul_left_cancel e)
  have base (u : Bool × B) : π (F u) = U u.1 := (act _ _).trans (hL _)
  have pos (p : Fin 3 × B) (i) (hi : i < m) : π (Z p i) = W p.1 i :=
    (act _ _).trans (proj _ _ hi.le)
  refine assemble F (fun p : Fin 3 × B => (s p.1,p.2)) (fun p => (t p.1,d p.1*p.2))
    Z edge ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,g⟩ ⟨j,h⟩ eq
    have e := congrArg π eq
    rw [base,base] at e
    have ij : i = j := hu e
    subst j
    exact Prod.ext rfl (free (L i) g h eq)
  · intro p
    change R (P p.1 0) p.2 = R (L (s p.1)) p.2
    rw [start]
  · intro p
    change R (P p.1 m) p.2 = R (L (t p.1)) (↑(d p.1*p.2) : G)
    simp only [last,hr,Subgroup.coe_mul,hd,mul_assoc]
  · intro p i hi
    simp only [Z,hr]
    exact translateHaar hx _ _ _ (step _ _ hi)
  · intro p i li hi u h
    have eq := congrArg π h
    rw [pos _ _ hi,base] at eq
    exact away _ _ li hi _ eq
  · rintro ⟨e,g⟩ i li hi ⟨k,h⟩ j lj hj he
    have eq := congrArg π he
    rw [pos _ _ hi,pos _ _ hj] at eq
    obtain ⟨ek,ij⟩ := sep e i li hi k j lj hj eq
    subst k j
    exact ⟨Prod.ext rfl (free (P e i) g h he),rfl⟩

/-- The odd order group input. A last nontrivial derived subgroup in a
finite solvable group supplies this abelian normal subgroup. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v

/-- Finite path input. In a quotient of the minimal group, find three
equally long paths. The first joins the two branch points. For a theta
the other paths also join them. For a barbell the other two are loops,
one at each branch point. A path length
of two is allowed only for a theta. The quotient may be an isomorphism. -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ ∀ u ∈ N, ∀ v ∈ N, Commute u v) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro groups paths G _ _ a b X gen odd ha hb hX
  obtain ⟨ne,hx⟩ := hX
  by_cases hc : Commute a b
  · exact Or.inl (smallBound odd ha hb ne hc hx)
  obtain ⟨Q, gq, fq, p, hp, hn, minQ⟩ := minimal hc
  have genQ : Subgroup.closure ({p a,p b} : Set Q) = ⊤ := by
    have e := MonoidHom.map_closure p ({a,b} : Set G)
    rw [gen,Subgroup.map_top_of_surjective p hp,Set.image_insert_eq,Set.image_singleton] at e
    exact e.symm
  have oddQ := odd.of_dvd_nat (Subgroup.card_dvd_of_surjective p hp)
  have met := groups Q (p a) (p b) genQ oddQ hn
  obtain ⟨A, ga, fa, q, l, θ, U, W, hq, lo, up, extra, hu, ini, fin, edge, away, sep⟩ :=
    paths Q (p a) (p b) genQ oddQ hn met minQ
  let f := q.comp p
  have hf : Function.Surjective f := hq.comp hp
  have oddA := odd.of_dvd_nat (Subgroup.card_dvd_of_surjective f hf)
  have size := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_surjective f hf)
  let m := 2 ^ l
  have hm : 1 < m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : l ≠ 0)
  have count := countPositions hm U W hu away sep
  have extra5 : l = 5 → 90 ≤ Nat.card A := by omega
  have bound : 5 ^ l ≤ Nat.card G ^ 2 :=
    (scaleBound lo (by omega : l ≤ 5) oddA count extra5).trans (Nat.pow_le_pow_left size _)
  let π := fun u : Bool × G => (u.1, f u.2)
  let R := fun (u : Bool × G) (g : G) => (u.1, u.2*g)
  let s : Fin 3 → Bool := ![false,false,!θ]
  let t : Fin 3 → Bool := ![true,θ,true]
  obtain ⟨D,L,P,d0,ker,rep,start,last,proj,step⟩ :=
    raiseThree (m := m) f hf π (fun _ => rfl) R (fun _ _ => rfl)
      (localHaar a b f hx rfl) s t rfl rfl U W ini fin edge
  rcases degenerate hm π R (fun _ _ => rfl) θ s t rfl rfl U W hu away sep ini fin
    D L P start last proj step d0 with (loop | pair) | ⟨dx,dy,diff⟩
  · exact Or.inl ⟨l,extra loop.1,by omega,bound.trans (Nat.le_mul_of_pos_left _ (by decide)),loop.2⟩
  · refine Or.inl ⟨l+1,by omega,by omega,?_,?_⟩
    · rw [pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ bound
    · rw [pow_succ]
      exact pair
  let B := Subgroup.closure ({D 1,D 2} : Set G)
  have sub : B ≤ f.ker := by
    apply (Subgroup.closure_le f.ker).2
    intro w hw
    rcases (show w = D 1 ∨ w = D 2 from hw) with rfl | rfl
    · exact ker 1
    · exact ker 2
  have mem (e) : D e ∈ B := by
    fin_cases e
    · change D 0 ∈ B
      rw [d0]
      exact B.one_mem
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  let d : Fin 3 → B := fun e => ⟨D e,mem e⟩
  have genB : Subgroup.closure ({d 1,d 2} : Set B) = ⊤ := by
    have he : ({d 1,d 2} : Set B) = B.subtype ⁻¹' ({D 1,D 2} : Set G) := by
      ext z
      simp [Subtype.ext_iff,d]
    rw [he]
    exact Subgroup.closure_preimage_eq_top ({D 1,D 2} : Set G)
  have ne1 (i) (hi : D i ≠ 1) : d i ≠ 1 := fun e => hi (congrArg B.subtype e)
  have ne2 (h : θ = true) : d 1 ≠ d 2 := fun e => diff h (congrArg B.subtype e)
  have oddB := odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card B)
  have sz : Nat.card A * Nat.card B ≤ Nat.card G := by
    calc
      _ ≤ Nat.card A * Nat.card f.ker := Nat.mul_le_mul_left _ (Subgroup.card_le_of_le sub)
      _ = Nat.card G := by
        simpa only [Subgroup.index_ker,f.range_eq_top_of_surjective hf,Subgroup.card_top]
          using f.ker.index_mul_card
  obtain ⟨Y,desc,adj⟩ := compressed θ s t rfl rfl (d 1) (d 2) d (Subtype.ext d0) rfl rfl ne2
  refine Or.inr ⟨B,inferInstance,inferInstance,d 1,d 2,Y,genB,oddB,ne1 _ dx,ne1 _ dy,
    desc,l,Nat.card A,lo,by omega,oddA,count,extra5,sz,?_⟩
  exact realize a b hx f π (fun _ => rfl) R (fun _ _ => rfl) s t U W hu away sep
    D L P rep start last proj step B sub d (fun _ => rfl) Y adj

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

