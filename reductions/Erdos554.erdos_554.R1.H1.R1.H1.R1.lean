import OMAReductions.R_Erdos554_erdos_554_R1_H1_R1

-- Reduction Erdos554.erdos_554.R1.H1.R1.H1.R1 of step Erdos554.erdos_554.R1.H1.R1.H1
-- Credit: @kumagi

/-!
Use the incident-colour potential of Axenovich, Cames van Batenburg,
Janzer, Michel and Rundström (arXiv:2510.17981, Lemma 2.1), now with
integer weights and a variable base B. Choose a smallest subset
with total weight at least the original number of vertices. This forces
strict weighted expansion for every independent set of active vertices
in each colour.

At a vertex v let A be the neighbours in one colour and D the vertices
outside A reached in two steps, possibly including v. Split D into
isolated vertices Z and the rest R. A vertex of R has a unique parent
in A. Thus when bounding the three independent parts of A we need
to charge each vertex of R only once. For W the total weight we get
  B w(A) ≤ 3(w(A)+w(Z)) + w(R),
  B w(R) ≤ 3(W-B w(Z)).
These imply B(B-3) w(A) ≤ 3W.
Consequently each vertex sees at least B(B-3)/3 colours. This proves
an unconditional bound in the square-root range (see squareRootBound).
-/

namespace OMA.R_Erdos554_erdos_554_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

/-- Triangle side. The exponent 3/10 leaves slack below 1/3. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∃ B : ℕ, 6 ≤ B ∧ k^3 < B^10 ∧
    k * (B^k + 1) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

/-- Cycle side. Only expanding colourings with small weighted degrees
need to be considered. The weight counts missing colours on V. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ B : ℕ, 6 ≤ B → k^3 < B^10 → B*(B-3) ≤ 3*k →
    ∀ n : ℕ, ∀ C : TopEdgeLabeling (Fin n) (Fin k),
      (∀ i, ¬ cycleGraph 5 ⊑ C.labelGraph i) →
      ∀ V : Finset (Fin n),
      let w := fun x => B ^ (univ.filter fun i => ∀ y ∈ V, ¬ (C.labelGraph i).Adj x y).card
      (∀ i, ∀ S U : Finset (Fin n), S.Nonempty → S ⊆ U → U ⊆ V →
        (∀ x ∈ S, ∃ y ∈ V, (C.labelGraph i).Adj x y) →
        (∀ x ∈ S, ∀ y ∈ V, (C.labelGraph i).Adj x y → y ∈ U ∧ y ∉ S) →
        B * ∑ x ∈ S, w x < ∑ x ∈ U, w x) →
      (∀ i, ∀ v ∈ V,
        B*(B-3) * (∑ x ∈ V.filter ((C.labelGraph i).Adj v), w x) ≤ 3 * ∑ x ∈ V, w x) →
      (∀ v ∈ V, B*(B-3) ≤ 3 * (univ.filter fun i => ∃ x ∈ V, (C.labelGraph i).Adj v x).card) →
      ∑ x ∈ V, w x ≤ B^k

variable {n k : ℕ}

set_option maxHeartbeats 1200000 in
lemma closePath {G : SimpleGraph (Fin n)} {v a b c d : Fin n}
    (ha : G.Adj v a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hd : G.Adj v d) (vb : v ≠ b) (vc : v ≠ c) (ac : a ≠ c) (ad : a ≠ d)
    (bd : b ≠ d) : cycleGraph 5 ⊑ G := by
  let f : Fin 5 → Fin n := ![v,a,b,c,d]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,ha.ne,hab.ne,hbc.ne,hcd.ne,hd.ne,vb,vc,ac,ad,bd,
        ha.ne.symm,hab.ne.symm,hbc.ne.symm,hcd.ne.symm,hd.ne.symm,
        vb.symm,vc.symm,ac.symm,ad.symm,bd.symm]
  refine ⟨⟨⟨f,?_⟩,inj⟩⟩
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | exact absurd e (by decide)
    | simpa [f] using ha
    | simpa [f] using ha.symm
    | simpa [f] using hab
    | simpa [f] using hab.symm
    | simpa [f] using hbc
    | simpa [f] using hbc.symm
    | simpa [f] using hcd
    | simpa [f] using hcd.symm
    | simpa [f] using hd
    | simpa [f] using hd.symm

lemma dominating (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      ∀ x ∈ S \ I, ∃ a ∈ I, G.Adj a x := by
  let F := S.powerset.filter fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  obtain ⟨I,hI,hi⟩ := F.exists_max_image card ⟨∅,by simp [F]⟩
  obtain ⟨hs,free⟩ := mem_filter.mp hI
  have sub := mem_powerset.mp hs
  refine ⟨I,sub,free,?_⟩
  intro x hx
  obtain ⟨hxs,hxi⟩ := mem_sdiff.mp hx
  by_contra! no
  have add : insert x I ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxs sub),?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl|haI <;> rcases mem_insert.mp hb with rfl|hbI
    · exact G.loopless.irrefl _
    · exact fun e => no b hbI e.symm
    · exact no a haI
    · exact free a haI b hbI
  have := hi _ add
  rw [card_insert_of_notMem hxi] at this
  omega

lemma threeWithCost (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (path : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      G.Adj a b → G.Adj b c → G.Adj c d → a ≠ c → a ≠ d → b ≠ d → False)
    (B T : ℕ) (w : Fin n → ℕ)
    (cost : Finset (Fin n) → ℕ)
    (split : ∀ X ⊆ S, ∀ I ⊆ X, cost (X \ I) + cost I = cost X)
    (bound : ∀ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      B * ∑ x ∈ I, w x ≤ T + cost I) :
    B * ∑ x ∈ S, w x ≤ 3*T + cost S := by
  obtain ⟨I,si,fi,di⟩ := dominating G S
  obtain ⟨J,sj,fj,dj⟩ := dominating G (S \ I)
  have ss : S \ I ⊆ S := sdiff_subset
  have sr : (S \ I) \ J ⊆ S \ I := sdiff_subset
  have rest := bound _ (sr.trans ss) (by
    intro b hb c hc e
    obtain ⟨a,ha,ab⟩ := di b (sr hb)
    obtain ⟨d,hd,dc⟩ := dj c hc
    exact path a (si ha) b (ss (sr hb)) c (ss (sr hc)) d (ss (sj hd)) ab e dc.symm
      (fun eq => (mem_sdiff.mp (sr hc)).2 (eq ▸ ha))
      (fun eq => (mem_sdiff.mp (sj hd)).2 (eq ▸ ha))
      (fun eq => (mem_sdiff.mp hb).2 (eq.symm ▸ hd)))
  rw [← sum_sdiff si,← sum_sdiff sj,mul_add,mul_add]
  have c₁ := split S (Subset.refl _) I si
  have c₂ := split _ ss J sj
  have := bound I si fi
  have := bound J (sj.trans ss) fj
  omega

/-- Adjacent vertices of the second layer must share every choice of
parent, since distinct parents would close a five-cycle. -/
lemma sameParent (G : SimpleGraph (Fin n)) (free : ¬ cycleGraph 5 ⊑ G)
    {v p x y q : Fin n} (vp : G.Adj v p) (px : G.Adj p x)
    (xy : G.Adj x y) (qy : G.Adj q y) (vq : G.Adj v q)
    (vx : v ≠ x) (vy : v ≠ y) (nx : ¬ G.Adj v x) (ny : ¬ G.Adj v y) :
    p = q := by
  by_contra ne
  exact free (closePath vp px xy qy.symm vq vx vy
    (fun e => ny (e ▸ vp)) ne (fun e => nx (e.symm ▸ vq)))

lemma unionBound (A D : Finset (Fin n)) (w : Fin n → ℕ) :
    ∑ x ∈ A ∪ D, w x ≤ (∑ x ∈ A, w x) + ∑ x ∈ D, w x := by
  rw [← sum_union_inter]
  omega

set_option maxHeartbeats 1000000 in
lemma degreeBound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (free : ¬ cycleGraph 5 ⊑ G)
    (V : Finset (Fin n)) (w : Fin n → ℕ) (B : ℕ)
    (expand : ∀ S U : Finset (Fin n), S.Nonempty → S ⊆ U → U ⊆ V →
        (∀ x ∈ S, ∃ y ∈ V, G.Adj x y) →
        (∀ x ∈ S, ∀ y ∈ V, G.Adj x y → y ∈ U ∧ y ∉ S) →
        B * ∑ x ∈ S, w x < ∑ x ∈ U, w x)
    (v : Fin n) (hv : v ∈ V) :
    B*(B-3) * (∑ x ∈ V.filter (G.Adj v), w x) ≤ 3 * ∑ x ∈ V, w x := by
  let A := V.filter (G.Adj v)
  let D := V.filter fun x => ¬ G.Adj v x ∧ ∃ p ∈ A, G.Adj p x
  let Z := D.filter fun x => ∀ y ∈ D, ¬ G.Adj x y
  let R := D \ Z
  let E := fun (S : Finset (Fin n)) => R.filter fun y => ∃ x ∈ S, G.Adj x y
  have av : A ⊆ V := filter_subset _ _
  have dv : D ⊆ V := filter_subset _ _
  have zd : Z ⊆ D := filter_subset _ _
  have rd : R ⊆ D := sdiff_subset
  have adj (x) (hx : x ∈ A) : G.Adj v x := (mem_filter.mp hx).2
  have ex (S T : Finset (Fin n)) (st : S ⊆ T) (tv : T ⊆ V)
      (act : ∀ x ∈ S, ∃ y ∈ V, G.Adj x y)
      (closed : ∀ x ∈ S, ∀ y ∈ V, G.Adj x y → y ∈ T) :
      ∀ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
        B * ∑ x ∈ I, w x ≤ ∑ x ∈ T, w x := by
    intro I si ind
    rcases I.eq_empty_or_nonempty with e|ne
    · simp [e]
    exact (expand I T ne (si.trans st) tv (fun x hx => act x (si hx))
      (fun x hx y hy e => ⟨closed x (si hx) y hy e,fun h => ind x hx y h e⟩)).le
  have actA (x) (hx : x ∈ A) : ∃ y ∈ V, G.Adj x y := ⟨v,hv,(adj x hx).symm⟩
  have actD (x) (hx : x ∈ D) : ∃ y ∈ V, G.Adj x y := by
    obtain ⟨_,_,p,hp,e⟩ := mem_filter.mp hx
    exact ⟨p,av hp,e.symm⟩
  have away (x) (hx : x ∈ D) (y) (hy : y ∈ D) (e : G.Adj x y) : v ≠ x :=
    fun eq => (mem_filter.mp hy).2.1 (eq.symm ▸ e)
  have unique (x) (hx : x ∈ R) (p q) (hp : p ∈ A) (hq : q ∈ A)
      (px : G.Adj p x) (qx : G.Adj q x) : p = q := by
    have h : ¬ ∀ y ∈ D, ¬ G.Adj x y :=
      fun all => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨rd hx,all⟩)
    push Not at h
    obtain ⟨y,hy,xy⟩ := h
    obtain ⟨_,ny,t,ht,ty⟩ := mem_filter.mp hy
    have aux (r) (hr : r ∈ A) (rx : G.Adj r x) : r = t :=
      sameParent G free (adj r hr) rx xy ty (adj t ht)
        (away x (rd hx) y hy xy) (away y hy x (rd hx) xy.symm) (mem_filter.mp (rd hx)).2.1 ny
    exact (aux p hp px).trans (aux q hq qx).symm
  have iso (x) (hx : x ∈ Z) (y) (hy : y ∈ D) : ¬ G.Adj x y := (mem_filter.mp hx).2 y hy
  have globalBound := ex D V dv (Subset.refl _) actD (fun _ _ _ hy _ => hy)
  have hz := globalBound Z zd (fun x hx y hy => iso x hx y (zd hy))
  -- The isolated vertices can join each of the three independent classes.
  have rest : B * ∑ x ∈ R, w x ≤ 3*((∑ x ∈ V, w x) - B * ∑ x ∈ Z, w x) := by
    refine threeWithCost G R ?_ B ((∑ x ∈ V, w x) - B * ∑ x ∈ Z, w x) w (fun _ => 0) (by simp) ?_
    · intro a ha b hb c hc d hd ab bc cd ac ad bd
      obtain ⟨_,na,p,hp,pa⟩ := mem_filter.mp (rd ha)
      obtain ⟨_,nb,q,hq,qb⟩ := mem_filter.mp (rd hb)
      obtain ⟨_,nc,r,hr,rc⟩ := mem_filter.mp (rd hc)
      obtain ⟨_,nd,t,ht,td⟩ := mem_filter.mp (rd hd)
      have va := away _ (rd ha) _ (rd hb) ab
      have vb := away _ (rd hb) _ (rd hc) bc
      have vc := away _ (rd hc) _ (rd hd) cd
      have vd := away _ (rd hd) _ (rd hc) cd.symm
      have pq := sameParent G free (adj p hp) pa ab qb (adj q hq) va vb na nb
      have qr := sameParent G free (adj q hq) qb bc rc (adj r hr) vb vc nb nc
      have rt := sameParent G free (adj r hr) rc cd td (adj t ht) vc vd nc nd
      subst t r q
      exact free (closePath pa ab bc cd td qb.ne rc.ne ac ad bd)
    · intro I si ind
      have dis : Disjoint I Z := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (si hx)).2
      have joint := globalBound (I ∪ Z) (union_subset (si.trans rd) zd) (by
        intro x hx y hy e
        rcases mem_union.mp hx with ix|zx
        · rcases mem_union.mp hy with iy|zy
          · exact ind x ix y iy e
          · exact iso y zy x (rd (si ix)) e.symm
        · exact iso x zx y (union_subset (si.trans rd) zd hy) e)
      rw [sum_union dis,mul_add] at joint
      omega
  -- For a nonisolated boundary vertex there is exactly one parent.
  -- Charge its weight only to the part containing this parent.
  have first : B * ∑ x ∈ A, w x ≤
      3*((∑ x ∈ A, w x) + ∑ x ∈ Z, w x) + ∑ x ∈ E A, w x := by
    refine threeWithCost G A ?_ B _ w (fun S => ∑ x ∈ E S, w x) ?_ ?_
    · intro a ha b hb c hc d hd ab bc cd ac ad bd
      exact free (closePath (adj a ha) ab bc cd (adj d hd)
        (adj b hb).ne (adj c hc).ne ac ad bd)
    · intro X sx I si
      have dis : Disjoint (E (X \ I)) (E I) := by
        apply Finset.disjoint_left.mpr
        intro x h g
        obtain ⟨xr,p,hp,px⟩ := mem_filter.mp h
        obtain ⟨_,q,hq,qx⟩ := mem_filter.mp g
        have eq := unique x xr p q (sx (mem_sdiff.mp hp).1) (sx (si hq)) px qx
        exact (mem_sdiff.mp hp).2 (eq.symm ▸ hq)
      have eq : E (X \ I) ∪ E I = E X := by
        ext x
        simp only [E,mem_union,mem_filter,mem_sdiff]
        grind
      exact (sum_union dis).symm.trans (congrArg (fun T => ∑ x ∈ T, w x) eq)
    · intro I si ind
      let U := A ∪ Z ∪ E I
      have iu : I ⊆ U := fun _ h => mem_union_left _ (mem_union_left _ (si h))
      have uv : U ⊆ V := union_subset (union_subset av (zd.trans dv))
        ((filter_subset _ R).trans (rd.trans dv))
      have closed (x) (hx : x ∈ I) (y) (hy : y ∈ V) (e : G.Adj x y) : y ∈ U := by
        by_cases a : G.Adj v y
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,a⟩))
        have yd : y ∈ D := mem_filter.mpr ⟨hy,a,x,si hx,e⟩
        by_cases z : y ∈ Z
        · exact mem_union_left _ (mem_union_right _ z)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yd,z⟩,x,hx,e⟩)
      have g := ex I U iu uv (fun x hx => actA x (si hx)) closed I (Subset.refl _) ind
      exact g.trans ((unionBound (A ∪ Z) (E I) w).trans (Nat.add_le_add_right (unionBound A Z w) _))
  have er : ∑ x ∈ E A, w x ≤ ∑ x ∈ R, w x := sum_le_sum_of_subset (filter_subset _ R)
  have h := Nat.mul_le_mul_left B first
  rw [mul_add,mul_left_comm B 3,mul_add] at h
  have hh := Nat.mul_le_mul_left B er
  change B*(B-3) * (∑ x ∈ A, w x) ≤ _
  rw [Nat.mul_sub_left_distrib,Nat.sub_mul,mul_assoc,mul_comm B 3,mul_assoc]
  omega

/- Pass to a subset minimizing cardinality among those retaining
at least the original order in total weight. Deleting the boundary
of an active independent set adds a missing colour at each of its
vertices and cannot decrease other surviving weights. -/
set_option maxHeartbeats 1000000 in
lemma extract (C : TopEdgeLabeling (Fin n) (Fin k)) (B : ℕ) (hb : 2 ≤ B) :
    let w := fun (T : Finset (Fin n)) x =>
      B ^ (univ.filter fun i => ∀ y ∈ T, ¬ (C.labelGraph i).Adj x y).card
    ∃ V : Finset (Fin n), n ≤ ∑ x ∈ V, w V x ∧
      ∀ i, ∀ S U : Finset (Fin n), S.Nonempty → S ⊆ U → U ⊆ V →
        (∀ x ∈ S, ∃ y ∈ V, (C.labelGraph i).Adj x y) →
        (∀ x ∈ S, ∀ y ∈ V, (C.labelGraph i).Adj x y → y ∈ U ∧ y ∉ S) →
        B * ∑ x ∈ S, w V x < ∑ x ∈ U, w V x := by
  let M := fun (T : Finset (Fin n)) x =>
    univ.filter fun i => ∀ y ∈ T, ¬ (C.labelGraph i).Adj x y
  let w := fun T x => B ^ (M T x).card
  let W := fun T => ∑ x ∈ T, w T x
  let F := univ.filter fun T => n ≤ W T
  have hF : F.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    calc
      n = ∑ _x : Fin n, (1 : ℕ) := by simp
      _ ≤ W univ := sum_le_sum fun x _ => Nat.one_le_pow _ _ (by omega)
  obtain ⟨V,hv,minimal⟩ := F.exists_min_image card hF
  have big := (mem_filter.mp hv).2
  refine ⟨V,big,?_⟩
  intro i S U ne su uv act closed
  let T := (V \ U) ∪ S
  have tv : T ⊆ V := union_subset sdiff_subset (su.trans uv)
  have smaller : T ⊂ V := by
    refine ⟨tv,?_⟩
    intro sub
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,e⟩ := act x hx
    obtain ⟨yu,ys⟩ := closed x hx y hy e
    rcases mem_union.mp (sub hy) with h|h
    · exact (mem_sdiff.mp h).2 yu
    · exact ys h
  have lose : W T < n := by
    by_contra! ge
    exact (card_lt_card smaller).not_ge
      (minimal T (mem_filter.mpr ⟨mem_univ _,ge⟩))
  have mono (x) : M V x ⊆ M T x := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,fun y hy => (mem_filter.mp hj).2 y (tv hy)⟩
  have gain (x) (hx : x ∈ S) : B * w V x ≤ w T x := by
    have ss : M V x ⊂ M T x := by
      refine ⟨mono x,fun sub => ?_⟩
      obtain ⟨z,hz,e⟩ := act x hx
      apply (mem_filter.mp (sub (show i ∈ M T x from ?_))).2 z hz e
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro y hy xy
      obtain ⟨yu,ys⟩ := closed x hx y (tv hy) xy
      rcases mem_union.mp hy with h|h
      · exact (mem_sdiff.mp h).2 yu
      · exact ys h
    unfold w
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (card_lt_card ss)
  have dis : Disjoint (V \ U) S := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (su h')
  have inc : B * ∑ x ∈ S, w V x ≤ ∑ x ∈ S, w T x := by
    rw [Finset.mul_sum]
    exact sum_le_sum gain
  have stay : ∑ x ∈ V \ U, w V x ≤ ∑ x ∈ V \ U, w T x :=
    sum_le_sum fun x _ => Nat.pow_le_pow_right (by omega) (card_le_card (mono x))
  change ∑ x ∈ T, w T x < n at lose
  change n ≤ ∑ x ∈ V, w V x at big
  change ∑ x ∈ V \ U ∪ S, w T x < n at lose
  rw [sum_union dis] at lose
  rw [← sum_sdiff uv] at big
  change B * ∑ x ∈ S, w V x < ∑ x ∈ U, w V x
  omega

/- Every vertex of a heavy subset sees many colours. -/
set_option maxHeartbeats 900000 in
lemma palette (C : TopEdgeLabeling (Fin n) (Fin k)) (V : Finset (Fin n))
    (B : ℕ) (hb : 6 ≤ B) :
    let w := fun x => B ^ (univ.filter fun i => ∀ y ∈ V, ¬ (C.labelGraph i).Adj x y).card
    B^k < ∑ x ∈ V, w x →
    (∀ i, ∀ v ∈ V, B*(B-3) * (∑ x ∈ V.filter ((C.labelGraph i).Adj v), w x) ≤
      3 * ∑ x ∈ V, w x) →
    ∀ v ∈ V, B*(B-3) ≤ 3 * (univ.filter fun i => ∃ x ∈ V, (C.labelGraph i).Adj v x).card := by
  intro w big cap v hv
  let W := ∑ x ∈ V, w x
  let P := univ.filter fun i => ∃ x ∈ V, (C.labelGraph i).Adj v x
  let M := univ.filter fun i => ∀ y ∈ V, ¬ (C.labelGraph i).Adj v y
  have hcard : P.card + M.card = k := by
    have eq : M = univ \ P := by
      ext i
      simp [P,M]
    rw [eq,add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have many : 1 < V.card := by
    by_contra! one
    have h : V = {v} := eq_singleton_iff_unique_mem.mpr ⟨hv,fun x hx => card_le_one.mp one x hx v hv⟩
    change B^k < W at big
    have e : W = B^M.card := by
      unfold W
      rw [h,sum_singleton]
    rw [e] at big
    exact big.not_ge (Nat.pow_le_pow_right (by omega) (by omega))
  have seen (x : Fin n) (hx : x ∈ V) (ne : v ≠ x) :
      ∃ i ∈ P, (C.labelGraph i).Adj v x := by
    have e : (C.labelGraph (C.get v x ne)).Adj v x :=
      (TopEdgeLabeling.labelGraph_adj v x).mpr ⟨ne,rfl⟩
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,x,hx,e⟩,e⟩
  obtain ⟨x,hx,ne⟩ := exists_mem_ne many v
  obtain ⟨i,hi,_⟩ := seen x hx ne.symm
  have pos : 0 < P.card := card_pos.mpr ⟨i,hi⟩
  let D := fun i => ∑ y ∈ V.filter ((C.labelGraph i).Adj v), w y
  have cover : W ≤ w v + ∑ i ∈ P, D i := by
    unfold D
    simp_rw [sum_filter]
    unfold W
    rw [sum_comm,← sum_erase_add _ _ hv,add_comm (w v)]
    apply Nat.add_le_add_right
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset v V))
    refine sum_le_sum ?_
    intro y hy
    obtain ⟨yn,yv⟩ := mem_erase.mp hy
    obtain ⟨j,hj,e⟩ := seen y yv yn.symm
    exact le_trans (by rw [if_pos e]) (single_le_sum (f := fun i =>
      if (C.labelGraph i).Adj v y then w y else 0) (fun _ _ => Nat.zero_le _) hj)
  have total : B*(B-3) * W ≤ B*(B-3) * w v + 3 * P.card * W := by
    apply (Nat.mul_le_mul_left (B*(B-3)) cover).trans
    rw [mul_add,Finset.mul_sum]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _i ∈ P, 3 * W := sum_le_sum fun j _ => cap j v hv
      _ = 3 * P.card * W := by rw [sum_const,smul_eq_mul]; ring
  have small : B * w v < W := by
    change B * B^M.card < W
    rw [← pow_succ']
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : M.card+1 ≤ k)) big
  have two : 2 ≤ P.card := by
    by_contra! one
    have ep : P.card = 1 := by omega
    rw [ep,mul_one] at total
    have lt : B*(B-3) * w v < B * W := by
      have h := Nat.mul_lt_mul_of_pos_left small (show 0 < B by omega)
      rw [mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) h
    have lb : (B+3)*W ≤ B*(B-3) * W := Nat.mul_le_mul_right W (by nlinarith [show B-3 ≥ 3 by omega])
    rw [add_mul] at lb
    omega
  have tiny : B*(B-3) * w v < W := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right (w v) (show B*(B-3) ≤ B^2 by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)))
    change B^2 * B^M.card < W
    rw [← pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : 2+M.card ≤ k)) big
  change B*(B-3) ≤ 3 * P.card
  by_contra! lt
  have lb := Nat.mul_le_mul_right W (show 3 * P.card + 1 ≤ B*(B-3) by omega)
  rw [add_mul,one_mul] at lb
  omega

/-- Unconditional bound for the cycle side in the square-root range. -/
theorem squareRootBound (k B : ℕ) (hb : 6 ≤ B) (wide : 3*k < B*(B-3)) :
    multicolourGraphRamsey k (cycleGraph 5) ≤ B^k+1 := by
  apply Nat.sInf_le
  intro C
  by_contra notEx
  have free := not_exists.mp notEx
  obtain ⟨V,big,expand⟩ := extract C B (by omega)
  have large := palette C V B hb big (fun i => degreeBound _ (free i) V _ B (expand i))
  rcases V.eq_empty_or_nonempty with h|⟨v,hv⟩
  · simp [h] at big
  have deg := large v hv
  have maxDeg := card_le_univ (univ.filter fun i => ∃ x ∈ V, (C.labelGraph i).Adj v x)
  rw [Fintype.card_fin] at maxDeg
  omega

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_R1_H1_R1.H1 := by
  rintro ⟨K₁,tri⟩ ⟨K₂,cyc⟩ m _
  refine ⟨max m (max K₁ K₂),?_⟩
  intro k hk
  obtain ⟨B,hb,scale,low⟩ := tri k (by omega)
  have up : multicolourGraphRamsey k (cycleGraph 5) ≤ B^k+1 := by
    by_cases wide : 3*k < B*(B-3)
    · exact squareRootBound k B hb wide
    apply Nat.sInf_le
    intro C
    by_contra notEx
    have free := not_exists.mp notEx
    obtain ⟨V,big,expand⟩ := extract C B (by omega)
    have cap := cyc k (by omega) B hb scale (by omega) _ C free V expand
      (fun i => degreeBound _ (free i) V _ B (expand i))
      (palette C V B hb big (fun i => degreeBound _ (free i) V _ B (expand i)))
    exact (Nat.lt_succ_self _).not_ge (big.trans cap)
  exact (Nat.mul_le_mul (show m ≤ k by omega) up).trans low

end OMA.R_Erdos554_erdos_554_R1_H1_R1_H1_R1
