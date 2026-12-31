import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @dchaplinsky

/-!
# Lifting three paths from a quotient of a two-rail graph

Following Derek Blair's proof for odd bi-Cayley graphs, first pass to a
minimal nonabelian quotient. The first hypothesis asks for the group
theory input, the second for a finite configuration of three paths over
a possibly further quotient. Both are statements about marked groups.

Here we handle commuting marks, lift the paths, extract a cycle in every
degenerate case and otherwise assemble the whole subdivision, including
the collision conditions for arbitrary choices of edge orientations.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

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

set_option maxHeartbeats 1300000 in
/-- A matching square or the two-layer boundary of a commuting rectangle. -/
theorem commuting {G : Type} [Group G] [Fintype G] {a b : G} {X : SimpleGraph (Bool × G)}
    (ho : Odd (Nat.card G)) (ha : a ≠ 1) (hb : b ≠ 1) (hc : Commute a b)
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2)))) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ 5 ^ k ≤ 5 * Nat.card G ^ 2 ∧ cycleGraph (2 ^ k) ⊑ X := by
  have matchEdge (g : G) : X.Adj (false,g) (true,g) := by
    rw [hx, fromRel_adj]
    exact ⟨by simp, Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  have railA (g : G) : X.Adj (false,g) (false,a*g) := by
    rw [hx, fromRel_adj]
    exact ⟨by
      intro e
      exact ha (mul_right_cancel ((congrArg Prod.snd e).symm.trans (one_mul g).symm)),
      Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
  have railB (g : G) : X.Adj (true,g) (true,b*g) := by
    rw [hx, fromRel_adj]
    exact ⟨by
      intro e
      exact hb (mul_right_cancel ((congrArg Prod.snd e).symm.trans (one_mul g).symm)),
      Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
  have eA : X.Adj (false,1) (false,a) := by simpa using railA 1
  have eB : X.Adj (true,1) (true,b) := by simpa using railB 1
  by_cases h : a = b ∨ b*a = 1
  · have sz : 1 < Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨a, 1, ha⟩
    have top : X.Adj (true,a) (true,1) := by
      rcases h with h | h
      · rw [h]
        exact eB.symm
      · simpa only [h] using railB a
    refine ⟨2, le_rfl, by decide, ?_, ?_⟩
    · obtain ⟨s,hs⟩ := ho
      have : 3 ≤ Nat.card G := by omega
      exact le_trans (by decide : 5 ^ 2 ≤ 5 * (3:ℕ)^2)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))
    · change cycleGraph 4 ⊑ X
      apply cyclicOrder (by decide) ![(false,1),(false,a),(true,a),(true,1)]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [ha,ha.symm] at hij ⊢
      · intro i
        fin_cases i
        · exact eA
        · exact matchEdge a
        · exact top
        · exact (matchEdge 1).symm
  · push Not at h
    obtain ⟨hab, hba⟩ := h
    have na : b*a ≠ a := fun e => hb (mul_right_cancel (e.trans (one_mul a).symm))
    have nb : b*a ≠ b := fun e => ha (mul_left_cancel (e.trans (mul_one b).symm))
    let F : Fin 4 → G := ![1,a,b,b*a]
    have inj : Function.Injective F := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [F,ha,ha.symm,hb,hb.symm,hab,hab.symm,hba,hba.symm,na,na.symm,nb,nb.symm] at hij ⊢
    have sz : 4 ≤ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective F inj
    refine ⟨3, by decide, by decide, ?_, ?_⟩
    · obtain ⟨s,hs⟩ := ho
      have : 5 ≤ Nat.card G := by omega
      exact le_trans (by decide : 5 ^ 3 ≤ 5 * (5:ℕ)^2)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))
    · change cycleGraph 8 ⊑ X
      apply cyclicOrder (by decide)
        ![(false,1),(false,a),(true,a),(true,b*a),(false,b*a),(false,b),(true,b),(true,1)]
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp [ha,ha.symm,hb,hb.symm,hab,hab.symm,hba,hba.symm,na,na.symm,nb,nb.symm] at hij ⊢
      · intro i
        have back : X.Adj (false,b*a) (false,b) := by
          rw [← hc.eq]
          exact (railA b).symm
        fin_cases i
        · exact eA
        · exact matchEdge a
        · exact railB a
        · exact (matchEdge (b*a)).symm
        · exact back
        · exact matchEdge b
        · exact eB.symm
        · exact (matchEdge 1).symm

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

lemma localRails {G A : Type} [Group G] [Group A] (a b : G) (f : G →* A)
    {X : SimpleGraph (Bool × G)} {Z : SimpleGraph (Bool × A)}
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))))
    (hz : Z = (SimpleGraph.fromRel (fun u v : Bool × A =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))))
    (u : Bool × G) (v : Bool × A) (h : Z.Adj (u.1, f u.2) v) :
    ∃ w, X.Adj u w ∧ (w.1, f w.2) = v := by
  let π := fun w : Bool × G => (w.1, f w.2)
  have hn : ∀ w, π w = v → u ≠ w := fun w hw he => h.ne ((congrArg π he).trans hw)
  rw [hz, fromRel_adj] at h
  rw [hx]
  let g := if u.1 then b else a
  have hg : f g = (if u.1 then f b else f a) := by simp [g,apply_ite f]
  rcases h.2 with (⟨hs,ht,he⟩ | ⟨hs,he⟩) | (⟨hs,ht,he⟩ | ⟨hs,he⟩)
  · have eq : π (true,u.2) = v := Prod.ext ht.symm he.symm
    exact ⟨_, ⟨hn _ eq, Or.inl (Or.inl ⟨hs,rfl,rfl⟩)⟩, eq⟩
  · have eq : π (u.1,g*u.2) = v := by
      refine Prod.ext hs ?_
      change f (g*u.2) = v.2
      rw [map_mul,hg,he]
    exact ⟨_, ⟨hn _ eq, Or.inl (Or.inr ⟨rfl,rfl⟩)⟩, eq⟩
  · have eq : π (false,u.2) = v := Prod.ext hs.symm he
    exact ⟨_, ⟨hn _ eq, Or.inr (Or.inl ⟨rfl,ht,rfl⟩)⟩, eq⟩
  · have eq : π (u.1,g⁻¹*u.2) = v := by
      refine Prod.ext hs.symm ?_
      change f (g⁻¹*u.2) = v.2
      dsimp only at he hs
      rw [map_mul,map_inv,hg,he,hs,inv_mul_cancel_left]
    exact ⟨_, ⟨hn _ eq, Or.inr (Or.inr ⟨rfl,(mul_inv_cancel_left g u.2).symm⟩)⟩, eq⟩

lemma translateRails {G : Type} [Group G] {a b : G} {X : SimpleGraph (Bool × G)}
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))))
    (u v : Bool × G) (g : G) (h : X.Adj u v) :
    X.Adj (u.1, u.2*g) (v.1, v.2*g) := by
  rw [hx, fromRel_adj] at h ⊢
  refine ⟨fun e => h.1 (Prod.ext (by
    have he := congrArg Prod.fst e
    exact he) (by
    have he := congrArg Prod.snd e
    exact mul_right_cancel he)), ?_⟩
  rcases h.2 with (⟨s,t,e⟩ | ⟨s,e⟩) | (⟨s,t,e⟩ | ⟨s,e⟩)
  · exact Or.inl (Or.inl ⟨s,t,congrArg (· * g) e⟩)
  · exact Or.inl (Or.inr ⟨s,(congrArg (· * g) e).trans (mul_assoc _ _ _)⟩)
  · exact Or.inr (Or.inl ⟨s,t,congrArg (· * g) e⟩)
  · exact Or.inr (Or.inr ⟨s,(congrArg (· * g) e).trans (mul_assoc _ _ _)⟩)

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
    (cycleGraph m ⊑ X ∨ cycleGraph (m*2) ⊑ X) ∨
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
  · exact Or.inl (Or.inl (loop 1 (by rw [hs,ht,b]; rfl) h))
  by_cases h' : D 2 = 1
  · exact Or.inl (Or.inl (loop 2 (by rw [hs,ht,b]; rfl) h'))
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
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))))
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
    exact translateRails hx _ _ _ (step _ _ hi)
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

/-- Group theory input. A smallest noncommutative quotient is metabelian
by the odd order theorem. Every nontrivial normal subgroup contains the
commutator of the two marks. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b : G),
    Subgroup.closure ({a,b} : Set G) = ⊤ → Odd (Nat.card G) → ¬ Commute a b →
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : G →* Q),
      Function.Surjective p ∧ ¬ Commute (p a) (p b) ∧
      (∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹)) ∧
      ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → p a * p b * (p a)⁻¹ * (p b)⁻¹ ∈ N

/-- Finite path input. In a quotient of the minimal group, find three
equally long paths. The first joins the two branch points. For a theta
the other paths also join them. For a barbell the other two are loops,
one at each branch point. The quotient map may be an isomorphism. -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹)) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
          (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro groups paths G _ _ a b X gen odd ha hb hx
  by_cases hc : Commute a b
  · exact Or.inl (commuting odd ha hb hc hx)
  obtain ⟨Q, gq, fq, p, hp, hn, met, minQ⟩ := groups G a b gen odd hc
  have genQ : Subgroup.closure ({p a,p b} : Set Q) = ⊤ := by
    have e := MonoidHom.map_closure p ({a,b} : Set G)
    rw [gen,Subgroup.map_top_of_surjective p hp,Set.image_insert_eq,Set.image_singleton] at e
    exact e.symm
  have oddQ := odd.of_dvd_nat (Subgroup.card_dvd_of_surjective p hp)
  obtain ⟨A, ga, fa, q, l, θ, U, W, hq, lo, up, extra, hu, ini, fin, edge, away, sep⟩ :=
    paths Q (p a) (p b) genQ oddQ hn met minQ
  let f := q.comp p
  have hf : Function.Surjective f := hq.comp hp
  have oddA := odd.of_dvd_nat (Subgroup.card_dvd_of_surjective f hf)
  have size := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_surjective f hf)
  let m := 2 ^ l
  have hm : 1 < m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : l ≠ 0)
  have count := countPositions hm U W hu away sep
  have bound : 5 ^ l ≤ Nat.card G ^ 2 :=
    (scaleBound (by omega : 1 ≤ l) up oddA count extra).trans (Nat.pow_le_pow_left size _)
  let π := fun u : Bool × G => (u.1, f u.2)
  let R := fun (u : Bool × G) (g : G) => (u.1, u.2*g)
  let s : Fin 3 → Bool := ![false,false,!θ]
  let t : Fin 3 → Bool := ![true,θ,true]
  obtain ⟨D,L,P,d0,ker,rep,start,last,proj,step⟩ :=
    raiseThree (m := m) f hf π (fun _ => rfl) R (fun _ _ => rfl)
      (localRails a b f hx rfl) s t rfl rfl U W ini fin edge
  rcases degenerate hm π R (fun _ _ => rfl) θ s t rfl rfl U W hu away sep ini fin
    D L P start last proj step d0 with (loop | pair) | ⟨dx,dy,diff⟩
  · exact Or.inl ⟨l,lo,by omega,bound.trans (Nat.le_mul_of_pos_left _ (by decide)),loop⟩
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
    desc,l,Nat.card A,by omega,up,oddA,count,extra,sz,?_⟩
  exact realize a b hx f π (fun _ => rfl) R (fun _ _ => rfl) s t U W hu away sep
    D L P rep start last proj step B sub d (fun _ => rfl) Y adj

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

