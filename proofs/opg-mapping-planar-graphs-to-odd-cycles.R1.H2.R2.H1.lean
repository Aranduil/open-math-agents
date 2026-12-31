import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2
import Mathlib

-- Credit: @Qwert-ly

section
open Classical Finset SimpleGraph Metric OMA.S_opg_mapping_planar_graphs_to_odd_cycles
namespace SquareDual
noncomputable section

abbrev Pt := ℤ × ℤ
abbrev Plane := ℝ × ℝ
abbrev Edge := Pt × Bool
def H (x y : ℤ) : Edge := ((x,y),false)
def W (x y : ℤ) : Edge := ((x,y),true)
def L (e : Edge) := e.1
def R (e : Edge) : Pt :=
  if e.2 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)
def A (e : Edge) : Pt :=
  if e.2 then (e.1.1-1,e.1.2) else e.1
def B (e : Edge) : Pt :=
  if e.2 then e.1 else (e.1.1,e.1.2-1)

variable {X I : Type}

def Joins (a b : I → X) (ok : I → Prop) (x y : X) : Prop :=
  ∀ S : X → Prop, (∀ i, ok i → (S (a i) ↔ S (b i))) → S x → S y

variable {a b : I → X} {ok : I → Prop} {x y z : X}

lemma back (h : Joins a b ok x y) : Joins a b ok y x := by
  intro S hs hy
  by_contra hx
  exact h (fun w => ¬ S w) (fun i hi => not_congr (hs i hi)) hx hy

lemma chain (h : Joins a b ok x y) (g : Joins a b ok y z) : Joins a b ok x z :=
  fun S hs => g S hs ∘ h S hs

lemma endpoint (a b : I → X) (ok : I → Prop) (x : X) (i : I) (hi : ok i) :
    Joins a b ok x (a i) ↔ Joins a b ok x (b i) :=
  ⟨fun h S hs hx => (hs i hi).mp (h S hs hx), fun h S hs hx => (hs i hi).mpr (h S hs hx)⟩

lemma line_const (S : ℤ → Prop) (h : ∀ i, S i ↔ S (i+1)) (x y : ℤ) : S x ↔ S y := by
  have aux (i : ℤ) : S 0 ↔ S i := by
    induction i using Int.induction_on with
    | zero => rfl
    | succ n ih => exact ih.trans (h _)
    | pred n ih => exact ih.trans (by simpa using (h (-(n : ℤ)-1)).symm)
  exact (aux x).symm.trans (aux y)

lemma full (x y : Pt) : Joins L R (fun _ => True) x y := by
  intro S hs hx
  apply (line_const (fun j => S (y.1,j)) (fun j => hs (W y.1 j) trivial) x.2 y.2).mp
  exact (line_const (fun i => S (i,x.2)) (fun i => hs (H i x.2) trivial) x.1 y.1).mp hx

def point (p : Pt) : Plane := (p.1,p.2)
def mesh (d : ℝ) (p : Pt) : Plane := (d*p.1,d*p.2)
def near (d : ℝ) (K : Set Plane) (p : Pt) := mesh d p ∈ thickening d K

lemma approx (d : ℝ) (hd : 0 < d) (u : Plane) : ∃ p, dist (mesh d p) u < d := by
  have one (x : ℝ) : |d * ↑⌊x/d⌋ - x| < d := by
    have a := (le_div_iff₀ hd).mp (Int.floor_le (x/d))
    have b := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨(⌊u.1/d⌋,⌊u.2/d⌋), by
    simpa [mesh, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro (one u.1) (one u.2)⟩

lemma narrow {d x : ℝ} (hd : 0 < d) {i j : ℤ}
    (hi : |d * i - x| < d) (hj : |d * j - x| < d) : i = j ∨ i+1 = j ∨ j+1 = i := by
  rw [abs_lt] at hi hj
  have b : (i : ℝ) - 2 < j ∧ (j : ℝ) - 2 < i := by
    constructor <;> apply lt_of_mul_lt_mul_left _ hd.le <;> linarith
  have : i - 2 < j ∧ j - 2 < i := by exact_mod_cast b
  omega

lemma cluster {d : ℝ} (hd : 0 < d) {K : Set Plane} (hc : IsPreconnected K)
    (S : Pt → Prop) (hs : ∀ e, near d K (A e) → near d K (B e) → (S (A e) ↔ S (B e)))
    {p q : Pt} (hp : near d K p) (hq : near d K q) (h : S p) : S q := by
  let U (T : Pt → Prop) := ⋃ i, ⋃ (_ : T i), ball (mesh d i) d
  have op (T : Pt → Prop) : IsOpen (U T) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have mem (T : Pt → Prop) (u : Plane) : u ∈ U T ↔ ∃ i, T i ∧ dist (mesh d i) u < d := by
    simp only [U, Set.mem_iUnion, exists_prop, Metric.mem_ball]
    constructor
    · rintro ⟨i, hi, hd⟩
      exact ⟨i, hi, by rwa [_root_.dist_comm] at hd⟩
    · rintro ⟨i, hi, hd⟩
      exact ⟨i, hi, by rwa [_root_.dist_comm]⟩
  by_contra hn
  let N (i : Pt) := ¬S i
  obtain ⟨v,hv,hpv⟩ := mem_thickening_iff.mp hp
  obtain ⟨w,hw,hqw⟩ := mem_thickening_iff.mp hq
  have cover : K ⊆ U S ∪ U N := by
    intro u _
    obtain ⟨i,hi⟩ := approx d hd u
    by_cases hi' : S i
    · exact Or.inl ((mem S u).mpr ⟨i,hi',hi⟩)
    · exact Or.inr ((mem N u).mpr ⟨i,hi',hi⟩)
  obtain ⟨u,hu,ha,hb⟩ := hc _ _ (op S) (op N) cover
    ⟨v,hv,(mem S v).mpr ⟨p,h,hpv⟩⟩ ⟨w,hw,(mem N w).mpr ⟨q,hn,hqw⟩⟩
  obtain ⟨⟨i,j⟩,hij,hi⟩ := (mem S u).mp ha
  obtain ⟨⟨k,l⟩,hkl,hk⟩ := (mem N u).mp hb
  simp only [mesh, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hi hk
  have close (a b : ℤ) (ha : |d*a-u.1| < d) (hb : |d*b-u.2| < d) : near d K (a,b) :=
    mem_thickening_iff.mpr ⟨u,hu,by simpa [mesh,Prod.dist_eq,Real.dist_eq] using And.intro ha hb⟩
  have c := close i j hi.1 hi.2
  have f := close k l hk.1 hk.2
  have g := close k j hk.1 hi.2
  have mid : S (k,j) := by
    rcases narrow hd hi.1 hk.1 with rfl | e | e
    · exact hij
    · subst k
      exact (hs (W (i+1) j) (by simpa [A,W] using c) g).mp (by simpa [A,W] using hij)
    · subst i
      simpa [A,W] using (hs (W (k+1) j) (by simpa [A,W] using g) c).mpr hij
  apply hkl
  rcases narrow hd hi.2 hk.2 with rfl | e | e
  · exact mid
  · subst l
    exact (hs (H k (j+1)) f (by simpa [B,H] using g)).mpr (by simpa [B,H] using mid)
  · subst j
    simpa [B,H] using (hs (H k (l+1)) g (by simpa [B,H] using f)).mp mid

lemma scale {J : Type} [Finite J] (K : J → Set Plane) (hc : ∀ i, IsCompact (K i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j, Disjoint (K i) (K j) →
      Disjoint (thickening d (K i)) (thickening d (K j)) := by
  have aux (p : J × J) : ∃ d : ℝ, 0 < d ∧ (Disjoint (K p.1) (K p.2) →
      Disjoint (thickening d (K p.1)) (thickening d (K p.2))) := by
    by_cases h : Disjoint (K p.1) (K p.2)
    · obtain ⟨d,hd,h'⟩ := h.exists_thickenings (hc _) (hc _).isClosed
      exact ⟨d,hd,fun _ => h'⟩
    · exact ⟨1,one_pos,fun a => (h a).elim⟩
  choose r hr h using aux
  let F := Set.range r ∪ {1}
  obtain ⟨d,hd,hle⟩ := Set.exists_min_image F id
    ((Set.finite_range r).union (Set.finite_singleton (1:ℝ)))
    (show F.Nonempty from ⟨1,Or.inr rfl⟩)
  refine ⟨d,?_,fun i j hij => ?_⟩
  · rcases hd with ⟨p,rfl⟩ | h1
    · exact hr p
    · rw [Set.mem_singleton_iff.mp h1]; exact one_pos
  · have le : d ≤ r (i,j) := hle _ (show r (i,j) ∈ F from Or.inl ⟨_,rfl⟩)
    exact (h (i,j) hij).mono (thickening_mono le _) (thickening_mono le _)

variable {V : Type} {m : ℕ}

def withinTag (f : Pt → V) (v : V) (e : Edge) := f (A e) = v ∧ f (B e) = v

structure Model (G : SimpleGraph V) (m : ℕ) where
  tag : Pt → V
  root : V → Pt
  gate : Fin m → Edge
  left : ∀ i, Joins A B (withinTag tag (tag (A (gate i)))) (root (tag (A (gate i)))) (A (gate i))
  right : ∀ i, Joins A B (withinTag tag (tag (B (gate i)))) (root (tag (B (gate i)))) (B (gate i))
  idx : Fin m ≃ G.edgeSet
  hit : ∀ i, s(tag (A (gate i)),tag (B (gate i))) = (idx i).val

lemma findGate (d : ℝ) (hd : 0 < d) (K : Set Plane) (hc : IsPreconnected K)
    (f : Pt → V) (root : V → Pt) (u v : V)
    (route : ∀ p, near d K p → f p = u ∨
      (f p = v ∧ Joins A B (withinTag f v) (root v) p))
    (start : ∃ p, near d K p ∧ f p = u ∧ Joins A B (withinTag f u) (root u) p)
    (stop : ∃ p, near d K p ∧ f p = v) (hne : u ≠ v) :
    ∃ e, s(f (A e), f (B e)) = s(u,v) ∧
      Joins A B (withinTag f (f (A e))) (root (f (A e))) (A e) ∧
      Joins A B (withinTag f (f (B e))) (root (f (B e))) (B e) := by
  obtain ⟨p,hp,fp,jp⟩ := start
  obtain ⟨q,hq,fq⟩ := stop
  let S (z : Pt) := f z = u ∧ Joins A B (withinTag f u) (root u) z
  by_contra bad
  have step (e : Edge) (ha : near d K (A e)) (hb : near d K (B e)) : S (A e) ↔ S (B e) := by
    constructor
    · rintro ⟨fa,ja⟩
      rcases route _ hb with fb | ⟨fb,jb⟩
      · exact ⟨fb,(endpoint A B (withinTag f u) _ e ⟨fa,fb⟩).mp ja⟩
      · exact (bad ⟨e,by rw [fa,fb],by rw [fa]; exact ja,by rw [fb]; exact jb⟩).elim
    · rintro ⟨fb,jb⟩
      rcases route _ ha with fa | ⟨fa,ja⟩
      · exact ⟨fa,(endpoint A B (withinTag f u) _ e ⟨fa,fb⟩).mpr jb⟩
      · exact (bad ⟨e,by rw [fa,fb,Sym2.eq_swap],by rw [fa]; exact ja,by rw [fb]; exact jb⟩).elim
  exact hne ((cluster hd hc S step hp hq ⟨fp,jp⟩).1.symm.trans fq)

lemma model [Fintype V] [Nonempty V] (G : SimpleGraph V) (hp : IsPlanar G) :
    ∃ m, Nonempty (Model G m) := by
  obtain ⟨pos,arc,inj,ai,ends,avoid,sep⟩ := hp
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let m := Fintype.card G.edgeSet
  let E : Fin m ≃ G.edgeSet := (Fintype.equivFin _).symm
  let g := fun i => arc (E i)
  have orient (i : Fin m) : ∃ u v, (E i).val = s(u,v) ∧ g i 0 = pos u ∧ g i 1 = pos v := by
    have h := ends (E i)
    change Sym2.map pos (E i).val = s(g i 0,g i 1) at h
    generalize (E i).val = e at h ⊢
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [Sym2.map_mk,Sym2.eq_iff] at h
      rcases h with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨u,v,rfl,a.symm,b.symm⟩
      · exact ⟨v,u,Sym2.eq_swap,b.symm,a.symm⟩
  choose s t he h0 h1 using orient
  have ne (i) : s i ≠ t i := by
    have edge : s(s i,t i) ∈ G.edgeSet := by rw [← he i]; exact (E i).property
    exact (show G.Adj (s i) (t i) from edge).ne
  let a : unitInterval := ⟨1/3,by constructor <;> norm_num⟩
  let b : unitInterval := ⟨2/3,by constructor <;> norm_num⟩
  have a0 : (0 : unitInterval) < a := by change (0:ℝ) < 1/3; norm_num
  have ab : a < b := by change (1:ℝ)/3 < 2/3; norm_num
  have b1 : b < (1 : unitInterval) := by change (2:ℝ)/3 < 1; norm_num
  let D (v : V) (i : Fin m) : Set unitInterval :=
    (if s i = v then Set.Icc 0 a else ∅) ∪ (if t i = v then Set.Icc b 1 else ∅)
  have dm (v i z) : z ∈ D v i ↔ (s i = v ∧ z ∈ Set.Icc 0 a) ∨ (t i = v ∧ z ∈ Set.Icc b 1) := by
    unfold D
    split_ifs <;> simp [*]
  let C (v : V) := {pos v} ∪ ⋃ i, g i '' D v i
  let M (i : Fin m) := g i '' Set.Icc a b
  have cm (v x) : x ∈ C v ↔ x = pos v ∨ ∃ i z, z ∈ D v i ∧ g i z = x := by
    simp only [C,Set.mem_union,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_image]
  have inside (z : unitInterval) (hz : z ≠ 0) (hz' : z ≠ 1) : z.val ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne z.property.1 (fun h => hz (Subtype.ext h.symm)),
      lt_of_le_of_ne z.property.2 (fun h => hz' (Subtype.ext h))⟩
  have core (v x) (hx : x ∈ C v) : x = pos v ∨
      ∃ i z, z ∈ D v i ∧ z.val ∈ Set.Ioo (0:ℝ) 1 ∧ g i z = x := by
    rcases (cm v x).mp hx with h | ⟨i,z,hz,rfl⟩
    · exact Or.inl h
    by_cases z0 : z = 0
    · subst z
      left
      rw [h0]
      rcases (dm ..).mp hz with h | h
      · rw [h.1]
      · exact ((a0.trans ab).not_ge h.2.1).elim
    by_cases z1 : z = 1
    · subst z
      left
      rw [h1]
      rcases (dm ..).mp hz with h | h
      · exact ((ab.trans b1).not_ge h.2.2).elim
      · rw [h.1]
    exact Or.inr ⟨i,z,hz,inside z z0 z1,rfl⟩
  have uniq (i j : Fin m) (z w : unitInterval) (hz : z.val ∈ Set.Ioo (0:ℝ) 1)
      (hw : w.val ∈ Set.Ioo (0:ℝ) 1) (h : g i z = g j w) : i = j ∧ z = w := by
    have ij : i = j := by
      by_contra hij
      exact sep _ _ (E.injective.ne hij) z w hz hw h
    subst j
    exact ⟨rfl,ai _ h⟩
  have mi {z : unitInterval} (hz : z ∈ Set.Icc a b) : z.val ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨a0.trans_le hz.1, hz.2.trans_lt b1⟩
  have cc (v u) (h : v ≠ u) : Disjoint (C v) (C u) := by
    apply Set.disjoint_left.mpr
    intro x hv hu
    rcases core v x hv with rfl | ⟨i,z,dz,hz,rfl⟩
    · rcases core u _ hu with h' | ⟨j,w,_,hw,h'⟩
      · exact h (inj h')
      · exact avoid _ _ hw _ h'
    · rcases core u _ hu with h' | ⟨j,w,dw,hw,h'⟩
      · exact avoid _ _ hz _ h'
      · obtain ⟨rfl,rfl⟩ := uniq j i w z hw hz h'
        rcases (dm ..).mp dz with d | d <;> rcases (dm ..).mp dw with e | e
        · exact h (d.1.symm.trans e.1)
        · exact ab.not_ge (e.2.1.trans d.2.2)
        · exact ab.not_ge (d.2.1.trans e.2.2)
        · exact h (d.1.symm.trans e.1)
  have mm (i j) (h : i ≠ j) : Disjoint (M i) (M j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,h'⟩
    exact h (uniq j i w z (mi hw) (mi hz) h').1.symm
  have mc (i v) (hs : s i ≠ v) (ht : t i ≠ v) : Disjoint (M i) (C v) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hv
    rcases core v _ hv with h | ⟨j,w,dw,hw,h⟩
    · exact avoid _ _ (mi hz) _ h
    · obtain ⟨rfl,rfl⟩ := uniq i j z w (mi hz) hw h.symm
      exact ((dm ..).mp dw).elim (fun e => hs e.1) (fun e => ht e.1)
  let K : V ⊕ Fin m → Set Plane := Sum.elim C M
  have compact : ∀ i, IsCompact (K i) := by
    rintro (v|i)
    · change IsCompact (C v)
      unfold C
      apply isCompact_singleton.union
      apply isCompact_iUnion
      intro i
      apply IsCompact.image _ (g i).continuous
      unfold D
      split_ifs <;> exact IsCompact.union (by first | exact isCompact_Icc | exact isCompact_empty)
        (by first | exact isCompact_Icc | exact isCompact_empty)
    · exact isCompact_Icc.image (g i).continuous
  obtain ⟨d,hd,dis⟩ := scale K compact
  let lab (p : Pt) : V :=
    if h : ∃ v, near d (C v) p then h.choose else
    if h : ∃ i, near d (M i) p then s h.choose else Classical.arbitrary V
  have fixC (v p) (hv : near d (C v) p) : lab p = v := by
    have h : ∃ u, near d (C u) p := ⟨v,hv⟩
    simp only [lab,dif_pos h]
    by_contra bad
    exact Set.disjoint_left.mp (dis (.inl _) (.inl _) (cc _ _ bad)) h.choose_spec hv
  choose close hc using approx d hd
  let root v := close (pos v)
  have nc (v p x) (hx : x ∈ C v) (h : dist (mesh d p) x < d) : near d (C v) p :=
    mem_thickening_iff.mpr ⟨x,hx,h⟩
  have joinC (v p) (hp : near d (C v) p) : Joins A B (withinTag lab v) (root v) p := by
    intro S hs hr
    have part {T : Set Plane} (sub : T ⊆ C v) (co : IsPreconnected T) {x y}
        (hx : near d T x) (hy : near d T y) (sx : S x) : S y := by
      have labT (w) (hw : near d T w) : lab w = v := by
        obtain ⟨z,hz,k⟩ := mem_thickening_iff.mp hw
        exact fixC v w (nc v w z (sub hz) k)
      exact cluster hd co S (fun e l r => hs e ⟨labT _ l,labT _ r⟩) hx hy sx
    obtain ⟨x,hx,hpx⟩ := mem_thickening_iff.mp hp
    rcases (cm ..).mp hx with rfl | ⟨i,z,hz,rfl⟩
    · exact part (T := {pos v}) (by intro y hy; exact Or.inl hy) isPreconnected_singleton
        (mem_thickening_iff.mpr ⟨_,rfl,hc _⟩) (mem_thickening_iff.mpr ⟨_,rfl,hpx⟩) hr
    · have run (U : Set unitInterval) (cu : IsPreconnected U) (sub : U ⊆ D v i) (zu : z ∈ U)
          (w : unitInterval) (wu : w ∈ U) (hw : g i w = pos v) : S p := by
        refine part (T := g i '' U) ?_ (cu.image _ (g i).continuous.continuousOn)
          (mem_thickening_iff.mpr ⟨pos v,⟨w,wu,hw⟩,hc _⟩)
          (mem_thickening_iff.mpr ⟨_,⟨z,zu,rfl⟩,hpx⟩) hr
        rintro _ ⟨y,hy,rfl⟩
        exact (cm ..).mpr (.inr ⟨i,y,sub hy,rfl⟩)
      rcases (dm ..).mp hz with ⟨e,h⟩ | ⟨e,h⟩
      · exact run _ isPreconnected_Icc (fun y hy => (dm ..).mpr (.inl ⟨e,hy⟩)) h
          0 ⟨le_rfl,a0.le⟩ (by rw [h0,e])
      · exact run _ isPreconnected_Icc (fun y hy => (dm ..).mpr (.inr ⟨e,hy⟩)) h
          1 ⟨b1.le,le_rfl⟩ (by rw [h1,e])
  have gates (i : Fin m) : ∃ e, s(lab (A e),lab (B e)) = (E i).val ∧
      Joins A B (withinTag lab (lab (A e))) (root (lab (A e))) (A e) ∧
      Joins A B (withinTag lab (lab (B e))) (root (lab (B e))) (B e) := by
    rw [he]
    refine findGate d hd (M i) (isPreconnected_Icc.image _ (g i).continuous.continuousOn)
      lab root (s i) (t i) ?_ ?_ ?_ (ne i)
    · intro p hp
      by_cases h : ∃ v, near d (C v) p
      · obtain ⟨v,hv⟩ := h
        rw [fixC _ _ hv]
        by_cases h' : s i = v
        · exact .inl h'.symm
        have ht : t i = v := by
          by_contra ht
          exact Set.disjoint_left.mp (dis (.inr _) (.inl _) (mc _ _ h' ht)) hp hv
        subst v
        exact .inr ⟨rfl,joinC _ _ hv⟩
      · have j : ∃ j, near d (M j) p := ⟨i,hp⟩
        have eq : j.choose = i := by
          by_contra hj
          exact Set.disjoint_left.mp (dis (.inr _) (.inr _) (mm _ _ hj)) j.choose_spec hp
        left
        simp only [lab,dif_neg h,dif_pos j,eq]
    · have c := nc (s i) _ (g i a) ((cm ..).mpr (.inr
        ⟨i,a,(dm ..).mpr (.inl ⟨rfl,a0.le,le_rfl⟩),rfl⟩)) (hc _)
      exact ⟨_,mem_thickening_iff.mpr ⟨_,⟨a,⟨le_rfl,ab.le⟩,rfl⟩,hc _⟩,fixC _ _ c,joinC _ _ c⟩
    · have c := nc (t i) _ (g i b) ((cm ..).mpr (.inr
        ⟨i,b,(dm ..).mpr (.inr ⟨rfl,le_rfl,b1.le⟩),rfl⟩)) (hc _)
      exact ⟨_,mem_thickening_iff.mpr ⟨_,⟨b,⟨ab.le,le_rfl⟩,rfl⟩,hc _⟩,fixC _ _ c⟩
  choose gate hit jl jr using gates
  exact ⟨m,⟨⟨lab,root,gate,jl,jr,E,hit⟩⟩⟩

-- Finite integral transports, tested against arbitrary vertex functions.
def transports (a b : I → X) (ok : I → Prop) (x y : X) (T : Finset I) (w : I → ℤ) :=
  (∀ i, ¬ok i → w i = 0) ∧ ∀ f : X → ℤ,
    ∑ i ∈ T, w i * (f (a i) - f (b i)) = f x - f y

lemma transport (h : Joins a b ok x y) :
    ∃ F : Finset I, ∀ T, F ⊆ T → ∃ w, transports a b ok x y T w := by
  let S (z : X) := ∃ F : Finset I, ∀ T, F ⊆ T → ∃ w, transports a b ok x z T w
  apply h S
  · intro i hi
    have add (p q : X) (c : ℤ) (eq : ∀ f : X → ℤ, c * (f (a i) - f (b i)) = f p - f q)
        (hp : S p) : S q := by
      obtain ⟨F,hF⟩ := hp
      refine ⟨insert i F, fun T hT => ?_⟩
      obtain ⟨hiT,sub⟩ := insert_subset_iff.mp hT
      obtain ⟨w,hw,he⟩ := hF T sub
      refine ⟨fun j => w j + if i = j then c else 0,?_,?_⟩
      · intro j hj
        have ne : i ≠ j := fun e => hj (e ▸ hi)
        simp [hw j hj,ne]
      · intro f
        simp only [add_mul, sum_add_distrib,he,ite_mul,zero_mul,sum_ite_eq,if_pos hiT,eq]
        ring
    exact ⟨add _ _ 1 (by intro; ring), add _ _ (-1) (by intro; ring)⟩
  · exact ⟨∅,fun T _ => ⟨fun _ => 0,by simp [transports]⟩⟩

lemma paths (s t : Fin m → V) :
    ∃ P : V → Fin m → ℤ, ∀ i, ∀ f : V → ℤ,
      ∑ j, (P (s i) j - P (t i) j) * (f (s j) - f (t j)) = f (s i) - f (t i) := by
  let J := Joins s t (fun _ => True)
  have ex (v : V) : ∃ w, J v w := ⟨v,fun _ _ h => h⟩
  let base (v : V) := Classical.choose (ex v)
  have same (i) : base (s i) = base (t i) := by
    have h : J (s i) (t i) := fun S hs => (hs i trivial).mp
    have eq : J (s i) = J (t i) :=
      funext fun w => propext ⟨chain (back h),chain h⟩
    unfold base
    have pick {p q : V → Prop} (h : p = q) (a : ∃ v, p v) (b : ∃ v, q v) :
        Classical.choose a = Classical.choose b := by subst q; rfl
    exact pick eq _ _
  have aux (v : V) : ∃ w, transports s t (fun _ => True) v (base v) univ w := by
    obtain ⟨F,hF⟩ := transport (show J v (base v) from (ex v).choose_spec)
    exact hF univ (subset_univ F)
  choose P hP using aux
  refine ⟨P,fun i f => ?_⟩
  simp only [sub_mul,sum_sub_distrib,(hP (s i)).2 f,(hP (t i)).2 f,same i]
  ring

def grad (C : Pt → ℤ) (e : Edge) := C (L e) - C (R e)
def divg (w : Edge → ℤ) (p : Pt) :=
  w (H p.1 p.2) - w (H p.1 (p.2+1)) + w (W (p.1+1) p.2) - w (W p.1 p.2)

lemma test (T : Finset Edge) (w : Edge → ℤ) (supp : ∀ e, e ∉ T → w e = 0) (p : Pt) :
    ∑ e ∈ T, w e * ((if A e = p then (1:ℤ) else 0) - (if B e = p then 1 else 0)) = divg w p := by
  have one (d : Edge) : (∑ e ∈ T, if e = d then w e else 0) = w d := by
    by_cases hd : d ∈ T
    · simp [hd]
    · simp [hd,supp d hd]
  have each (e : Edge) :
      w e * ((if A e = p then (1:ℤ) else 0) - (if B e = p then 1 else 0)) =
      (if e = H p.1 p.2 then w e else 0) - (if e = H p.1 (p.2+1) then w e else 0) +
      (if e = W (p.1+1) p.2 then w e else 0) - (if e = W p.1 p.2 then w e else 0) := by
    rcases e with ⟨⟨i,j⟩,b⟩
    cases b <;> simp [H,W,A,B,Prod.ext_iff,sub_eq_iff_eq_add,mul_sub,mul_ite]
  simp_rw [each]
  simp only [sum_sub_distrib,sum_add_distrib,one,divg]

lemma stokes (T : Finset Edge) (C : Pt → ℤ) (supp : ∀ e, e ∉ T → grad C e = 0)
    (f : Pt → ℤ) : ∑ e ∈ T, grad C e * (f (A e) - f (B e)) = 0 := by
  let U := T.image A ∪ T.image B
  have aux (p : Pt) : ∑ e ∈ T, grad C e *
      ((if A e = p then (1:ℤ) else 0) - (if B e = p then 1 else 0)) = 0 := by
    rw [test T _ supp]
    simp [divg,grad,L,R,H,W]
    ring
  calc
    _ = ∑ e ∈ T, ∑ p ∈ U, grad C e *
        ((if A e = p then (1:ℤ) else 0) - (if B e = p then 1 else 0)) * f p := by
      apply sum_congr rfl
      intro e he
      have a : A e ∈ U := mem_union_left _ (mem_image_of_mem _ he)
      have b : B e ∈ U := mem_union_right _ (mem_image_of_mem _ he)
      simp [mul_sub,sub_mul,ite_mul,mul_ite,sum_sub_distrib,a,b]
    _ = 0 := by rw [sum_comm]; simp_rw [← sum_mul,aux]; simp

lemma primitive (f : ℤ → ℤ) (c : ℤ) :
    ∃ g : ℤ → ℤ, g 0 = c ∧ ∀ x, g x - g (x+1) = f x := by
  let g (i : ℤ) := Int.inductionOn' (motive := fun _ => ℤ) i 0 c
    (fun x _ r => r - f x) (fun x _ r => r + f (x-1))
  refine ⟨g,by simp [g,Int.inductionOn'_self],fun x => ?_⟩
  by_cases h : 0 ≤ x
  · unfold g
    rw [Int.inductionOn'_add_one h]
    ring
  · have k : x+1 ≤ 0 := by omega
    have e : g (x+1-1) = g (x+1) + f (x+1-1) := by
      unfold g
      rw [Int.inductionOn'_sub_one k]
    simp only [add_sub_cancel_right] at e
    omega

lemma integrateGrid (w : Edge → ℤ) (h : ∀ p, divg w p = 0) : ∃ C, grad C = w := by
  obtain ⟨g,_,hg⟩ := primitive (fun x => w (H x 0)) 0
  choose C init step using fun x => primitive (fun y => w (W x y)) (g x)
  refine ⟨fun p => C p.1 p.2,?_⟩
  funext e
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b
  · let S (j : ℤ) := C x j - C (x+1) j = w (H x j)
    have eq (j) : S j ↔ S (j+1) := by
      have a := h (x,j)
      change w (H x j) - w (H x (j+1)) + w (W (x+1) j) - w (W x j) = 0 at a
      have b := step x j
      have c := step (x+1) j
      unfold S
      omega
    exact (line_const S eq 0 y).mp (by unfold S; rw [init,init,hg])
  · exact step x y

variable {G : SimpleGraph V}

namespace Model
variable (M : Model G m)

def s (i : Fin m) := M.tag (A (M.gate i))
def t (i : Fin m) := M.tag (B (M.gate i))

lemma adj (i) : G.Adj (M.s i) (M.t i) := by
  rw [← mem_edgeSet]
  change s(M.tag (A (M.gate i)),M.tag (B (M.gate i))) ∈ G.edgeSet
  rw [M.hit]
  exact (M.idx i).property

lemma gate_inj : Function.Injective M.gate := by
  intro i j h
  apply M.idx.injective
  apply Subtype.ext
  rw [← M.hit,← M.hit,h]

def allowed (e : Edge) := M.tag (A e) = M.tag (B e) ∨ ∃ i, M.gate i = e

def realize (T : Finset Edge) (D : Fin m → Fin m → ℤ) :=
  (∀ e ∈ T, M.allowed e) ∧ (∀ j, M.gate j ∈ T) ∧
    ∀ i, ∃ C : Pt → ℤ, (∀ e, e ∉ T → grad C e = 0) ∧ ∀ j, grad C (M.gate j) = D i j

lemma liftGrid (D : Fin m → Fin m → ℤ)
    (bal : ∀ i, ∀ f : V → ℤ, ∑ j, D i j * (f (M.s j) - f (M.t j)) = 0) :
    ∃ T, M.realize T D := by
  choose U hu using fun j => transport (M.left j)
  choose Z hz using fun j => transport (M.right j)
  let T := ((univ.image M.gate ∪ univ.biUnion U) ∪ univ.biUnion Z)
  choose u su using fun j => hu j T (fun _ h =>
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)))
  choose z sz using fun j => hz j T (fun _ h =>
    mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,h⟩))
  let F (j : Fin m) (e : Edge) := u j e + (if e = M.gate j then (1:ℤ) else 0) - z j e
  have hg (j) : M.gate j ∈ T :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have run (j) (f : Pt → ℤ) :
      ∑ e ∈ T, F j e * (f (A e) - f (B e)) = f (M.root (M.s j)) - f (M.root (M.t j)) := by
    simp only [F,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,(su j).2 f,(sz j).2 f,
      ite_mul,one_mul,zero_mul,sum_ite_eq',if_pos (hg j),s,t]
    ring
  have off (j e) (ne : M.tag (A e) ≠ M.tag (B e)) :
      F j e = if e = M.gate j then 1 else 0 := by
    have bad (v) : ¬withinTag M.tag v e := fun h => ne (h.1.trans h.2.symm)
    simp [F,(su j).1 e (bad _),(sz j).1 e (bad _)]
  refine ⟨T.filter M.allowed,fun e he => (mem_filter.mp he).2,
    fun j => mem_filter.mpr ⟨hg j,.inr ⟨j,rfl⟩⟩,fun i => ?_⟩
  let w (e : Edge) := if e ∈ T then ∑ j, D i j * F j e else 0
  have zero (e) (he : e ∉ T) : w e = 0 := if_neg he
  have testF (f : Pt → ℤ) : ∑ e ∈ T, w e * (f (A e) - f (B e)) = 0 := by
    calc
      _ = ∑ e ∈ T, ∑ j, D i j * (F j e * (f (A e) - f (B e))) := by
        apply sum_congr rfl
        intro e he
        simp only [w,if_pos he,sum_mul,mul_assoc]
      _ = 0 := by
        rw [sum_comm]
        simp_rw [← mul_sum,run]
        exact bal i (fun v => f (M.root v))
  obtain ⟨C,hC⟩ := integrateGrid w (fun p => (test T w zero p).symm.trans
    (testF (fun q => if q = p then 1 else 0)))
  refine ⟨C,fun e he => ?_,fun j => ?_⟩
  · rw [hC]
    by_cases h : e ∈ T
    · have bad : ¬M.allowed e := fun a => he (mem_filter.mpr ⟨h,a⟩)
      have ne : M.tag (A e) ≠ M.tag (B e) := fun a => bad (.inl a)
      have diff (j) : e ≠ M.gate j := fun a => bad (.inr ⟨j,a.symm⟩)
      have hn (j) : F j e = 0 := (off j e ne).trans (if_neg (diff j))
      simp [w,hn]
    · exact zero e h
  · rw [hC]
    have ne : M.tag (A (M.gate j)) ≠ M.tag (B (M.gate j)) := (M.adj j).ne
    have form (k) : F k (M.gate j) = if j = k then 1 else 0 := by
      simp only [off k _ ne, M.gate_inj.eq_iff]
    simp [w,hg,form]

lemma push (T : Finset Edge) (allow : ∀ e ∈ T, M.allowed e) (gate : ∀ i, M.gate i ∈ T)
    (C : Pt → ℤ) (supp : ∀ e, e ∉ T → grad C e = 0) (f : V → ℤ) :
    ∑ j, grad C (M.gate j) * (f (M.s j) - f (M.t j)) = 0 := by
  let g (e : Edge) := grad C e * (f (M.tag (A e)) - f (M.tag (B e)))
  change ∑ j, g (M.gate j) = 0
  rw [← sum_image M.gate_inj.injOn]
  refine (sum_subset (f := g) (s₂ := T) ?_ ?_).trans (stokes T C supp (fun p => f (M.tag p)))
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact gate i
  · intro e he ho
    rcases allow e he with h | ⟨i,rfl⟩
    · simp [g,h]
    · exact (ho (mem_image_of_mem _ (mem_univ i))).elim

lemma size {k : ℕ} (hg : ((4*k : ℕ) : ℕ∞) ≤ G.egirth) (w : Fin m → ℤ)
    (bal : ∀ f : V → ℤ, ∑ j, w j * (f (M.s j) - f (M.t j)) = 0)
    (i : Fin m) (hi : w i ≠ 0) : 4*k ≤ (univ.filter fun j => w j ≠ 0).card := by
  let U := univ.filter fun j => w j ≠ 0
  let e (j) := (M.idx j).val
  let F := U.image e
  let Q : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
  have sub : Q ≤ G := by
    intro a b hab
    have hF : s(a,b) ∈ F := hab.1
    obtain ⟨j,hj,h⟩ := mem_image.mp hF
    have hmem : s(a,b) ∈ G.edgeSet := by
      rw [← h]
      exact (M.idx j).property
    exact (mem_edgeSet (G := G) (v := a) (w := b)).mp hmem
  have adjQ (j) (hj : w j ≠ 0) : Q.Adj (M.s j) (M.t j) :=
    show s(M.s j, M.t j) ∈ F ∧ M.s j ≠ M.t j from
      ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,(M.hit j).symm⟩,(M.adj j).ne⟩
  let Q' := Q.deleteEdges {s(M.s i,M.t i)}
  have reach : Q'.Reachable (M.s i) (M.t i) := by
    by_contra bad
    let f (x : V) : ℤ := if Q'.Reachable (M.s i) x then 1 else 0
    have h := bal f
    rw [sum_eq_single i] at h
    · simp [f,bad] at h
      exact hi h
    · intro j _ hji
      by_cases hz : w j = 0
      · simp [hz]
      have a : Q'.Adj (M.s j) (M.t j) := by
        apply deleteEdges_adj.mpr
        refine ⟨adjQ j hz,fun eq => hji (M.idx.injective (Subtype.ext ?_))⟩
        exact (M.hit j).symm.trans ((Set.mem_singleton_iff.mp eq).trans (M.hit i))
      have iff : Q'.Reachable (M.s i) (M.s j) ↔ Q'.Reachable (M.s i) (M.t j) :=
        ⟨fun h => h.trans a.reachable, fun h => h.trans a.symm.reachable⟩
      simp [f,iff]
    · simp
  obtain ⟨u,p,hp,_⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨adjQ i hi,reach⟩
  have len : 4*k ≤ p.length := by
    exact_mod_cast hg.trans ((egirth_anti sub).trans (egirth_le_length hp))
  have bound : p.edges.toFinset ⊆ F := by
    intro a ha
    have mem := p.edges_subset_edgeSet (List.mem_toFinset.mp ha)
    change a ∈ (fromEdgeSet (F : Set (Sym2 V))).edgeSet at mem
    rw [edgeSet_fromEdgeSet] at mem
    exact mem.1
  have l := card_le_card bound
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges] at l
  exact len.trans (l.trans card_image_le)

lemma minimal (D : Fin m → Fin m → ℤ) (existsT : ∃ T, M.realize T D) :
    ∃ T, M.realize T D ∧ ∀ C : Pt → ℤ, (∀ e, e ∉ T → grad C e = 0) →
      (∀ i, grad C (M.gate i) = 0) → (∀ e, grad C e = 0 ∨ IsUnit (grad C e)) →
      ∀ e, grad C e = 0 := by
  obtain ⟨U,hU⟩ := existsT
  let F := U.powerset.filter fun T => M.realize T D
  obtain ⟨T,hT,best⟩ := F.exists_min_image Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hU⟩⟩
  obtain ⟨ts,ht⟩ := mem_filter.mp hT
  obtain ⟨al,ga,sol⟩ := ht
  refine ⟨T,⟨al,ga,sol⟩,fun C supp zero unit e => ?_⟩
  by_contra ne
  have he : e ∈ T := Classical.byContradiction fun h => ne (supp e h)
  obtain ⟨u,hu⟩ := (unit e).resolve_left ne
  apply (card_erase_lt_of_mem he).not_ge
  apply best
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp ts)),
    fun j hj => al _ (mem_of_mem_erase hj),fun j => mem_erase.mpr ⟨?_,ga j⟩,fun i => ?_⟩
  · rintro rfl
    exact ne (zero j)
  · obtain ⟨P,hP,eq⟩ := sol i
    let c := grad P e * ↑(u⁻¹)
    let Z (p) := P p - c * C p
    have eqZ (j) : grad Z j = grad P j - c * grad C j := by unfold grad Z; ring
    refine ⟨Z,fun j hj => ?_,fun j => by rw [eqZ,eq,zero,mul_zero,sub_zero]⟩
    rw [eqZ]
    by_cases je : j = e
    · subst j
      unfold c
      rw [← hu]
      simp [mul_assoc]
    · have off : j ∉ T := fun h => hj (mem_erase.mpr ⟨je,h⟩)
      rw [hP _ off,supp _ off,mul_zero,sub_zero]

end Model

lemma faces (T : Finset Edge) :
    ∃ (n : ℕ) (c : Pt → Fin n), Function.Surjective c ∧
      ∀ p q, c p = c q ↔ Joins L R (fun e => e ∉ T) p q := by
  let J := Joins L R (fun e => e ∉ T)
  have iff (p q) : J p = J q ↔ J p q := by
    constructor
    · intro e
      rw [e]
      exact fun _ _ h => h
    · intro h
      exact funext fun z => propext ⟨chain (back h),chain h⟩
  let U := insert ((0,0) : Pt) (T.image L ∪ T.image R)
  have sub : Set.range J ⊆ J '' (U : Set Pt) := by
    rintro _ ⟨p,rfl⟩
    apply full (0,0) p (fun q => J q ∈ J '' (U : Set Pt))
    · intro e _
      by_cases he : e ∈ T
      · exact iff_of_true ⟨_,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ he)),rfl⟩
          ⟨_,mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ he)),rfl⟩
      · have eq := (iff (L e) (R e)).mpr (fun S hs => (hs e he).mp)
        rw [eq]
    · exact ⟨_,mem_insert_self ..,rfl⟩
  have fin := (U.finite_toSet.image J).subset sub
  let _ : Fintype (Set.range J) := fin.fintype
  let E := Fintype.equivFin (Set.range J)
  refine ⟨_,fun p => E ⟨J p,p,rfl⟩,?_,?_⟩
  · intro i
    obtain ⟨⟨_,p,rfl⟩,rfl⟩ := E.surjective i
    exact ⟨p,rfl⟩
  · intro p q
    constructor
    · intro h
      have h' : (⟨J p,p,rfl⟩ : Set.range J) = ⟨J q,q,rfl⟩ := E.injective h
      exact (iff p q).mp (congrArg Subtype.val h')
    · intro h
      exact congrArg E (Subtype.ext ((iff p q).mpr h))

-- Geometry of a lattice edge and of a contraction supported near one endpoint.
def seg (e : Edge) (t : unitInterval) : Plane :=
  if e.2 then ((e.1.1 : ℝ), (e.1.2 : ℝ) + t)
  else ((e.1.1 : ℝ) + t, (e.1.2 : ℝ))

lemma seg0 (e) : seg e 0 = point (L e) := by simp [seg,L,point]
lemma seg1 (e) : seg e 1 = point (R e) := by
  rcases e with ⟨p,b⟩
  cases b <;> simp [seg,R,point]

def Mid (t : unitInterval) := t.val ∈ Set.Ioo (0:ℝ) 1

lemma mid_ne (i j : ℤ) (t : unitInterval) (h : Mid t) : (i : ℝ) + t ≠ j := by
  intro eq
  have a : (i : ℝ) < j := by linarith [h.1]
  have b : (j : ℝ) < i+1 := by linarith [h.2]
  have aa : i < j := by exact_mod_cast a
  have bb : j < i+1 := by exact_mod_cast b
  omega

lemma seg_ne (e) (t) (h : Mid t) (p) : seg e t ≠ point p := by
  unfold seg
  split
  · exact fun eq => mid_ne _ _ _ h (congrArg Prod.snd eq)
  · exact fun eq => mid_ne _ _ _ h (congrArg Prod.fst eq)

lemma uniqueSeg (e f) (t u) (ht : Mid t) (hu : Mid u) (eq : seg e t = seg f u) : e = f := by
  have aux (i j : ℤ) (eq : (i : ℝ) + t = (j : ℝ) + u) : i = j := by
    have h : (i : ℝ) < j + 1 ∧ (j : ℝ) < i + 1 := by
      constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]
    have : i < j + 1 ∧ j < i + 1 := by exact_mod_cast h
    omega
  rcases e with ⟨⟨i,j⟩,a⟩
  rcases f with ⟨⟨k,l⟩,b⟩
  cases a <;> cases b <;> simp [seg] at eq ⊢
  · exact ⟨aux _ _ eq.1,eq.2⟩
  · exact (mid_ne i k t ht eq.1).elim
  · exact (mid_ne j l t ht eq.2).elim
  · exact ⟨eq.1,aux _ _ eq.2⟩

def tent (x : ℝ) := max 0 (1 - |x|)

lemma touching {i j : ℤ} {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (h : tent ((i : ℝ) + t - j) ≠ 0) : j = i ∨ j = i+1 := by
  have h' : |(i : ℝ) + t - j| < 1 := by
    by_contra! k
    exact h (max_eq_left (by linarith))
  rw [abs_lt] at h'
  have b : (i : ℝ) - 1 < j ∧ (j : ℝ) < i + 2 := by constructor <;> linarith
  have : i - 1 < j ∧ j < i + 2 := by exact_mod_cast b
  omega

lemma touch0 {i j : ℤ} (h : tent ((i : ℝ) - j) ≠ 0) : j = i := by
  have h' : |(i : ℝ) - j| < 1 := by
    by_contra! k
    exact h (max_eq_left (by linarith))
  rw [abs_lt] at h'
  have : -1 < i - j ∧ i - j < 1 := by exact_mod_cast h'
  omega

def weight (q : Pt) (x : Plane) := tent (x.1 - q.1) * tent (x.2 - q.2)

lemma fixPoint (q z : Pt) (ne : z ≠ q) : weight q (point z) = 0 := by
  by_contra bad
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp bad
  exact ne (Prod.ext (touch0 a).symm (touch0 b).symm)

lemma fixSeg (q : Pt) (e) (a : L e ≠ q) (b : R e ≠ q) (t) :
    weight q (seg e t) = 0 := by
  by_contra bad
  rcases e with ⟨⟨i,j⟩,d⟩
  cases d <;> simp only [weight,seg,Bool.false_eq_true,if_false,if_true] at bad
  · obtain ⟨x,y⟩ := mul_ne_zero_iff.mp bad
    rcases touching t.property.1 t.property.2 x with h | h
    · exact a (Prod.ext h.symm (touch0 y).symm)
    · exact b (Prod.ext h.symm (touch0 y).symm)
  · obtain ⟨x,y⟩ := mul_ne_zero_iff.mp bad
    rcases touching t.property.1 t.property.2 y with h | h
    · exact a (Prod.ext (touch0 x).symm h.symm)
    · exact b (Prod.ext (touch0 x).symm h.symm)

lemma flat {x y a b : ℝ} (lt : x < y)
    (eq : x + tent (x-a) * tent b = y + tent (y-a) * tent b) :
    b = 0 ∧ a ≤ x ∧ y ≤ a+1 := by
  have bd : tent (x-a) - tent (y-a) ≤ y-x := by
    have h : |y-a| ≤ |x-a| + (y-x) := by
      simpa only [show x-a+(y-x) = y-a by ring,abs_of_pos (sub_pos.mpr lt)]
        using abs_add_le (x-a) (y-x)
    have l : 1 - |y-a| ≤ tent (y-a) := le_max_right _ _
    have k : 0 ≤ tent (y-a) := le_max_left _ _
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  have k : 0 ≤ tent b := le_max_left _ _
  have up : tent b ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg b])
  have one : tent b = 1 := by
    apply le_antisymm up
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith [mul_le_mul_of_nonneg_right bd k]
  have bz : b = 0 := abs_eq_zero.mp (by unfold tent at one; rw [max_def] at one; split at one <;> linarith [abs_nonneg b])
  rw [one,mul_one,mul_one] at eq
  have t_le_a {u : ℝ} (h : u ≤ a) : tent (u - a) = max 0 (1 - (a - u)) := by
    unfold tent
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rw [show 1 - -(u - a) = 1 - (a - u) by ring]
  have t_ge {u : ℝ} (h : a + 1 ≤ u) : tent (u - a) = 0 := by
    unfold tent
    rw [abs_of_nonneg (by linarith)]
    rw [max_eq_left (by linarith)]
  have t_mid {u : ℝ} (h1 : a ≤ u) (h2 : u ≤ a + 1) : tent (u - a) = 1 - (u - a) := by
    unfold tent
    rw [abs_of_nonneg (by linarith)]
    rw [max_eq_right (by linarith)]
  have hxa : a ≤ x := by
    by_contra hcon
    have hx : x < a := lt_of_not_ge hcon
    have hxlt : x + tent (x - a) < a + 1 := by
      rw [t_le_a (le_of_lt hx)]
      rcases le_total 0 (1 - (a - x)) with h0 | h0
      · rw [max_eq_right h0]; linarith
      · rw [max_eq_left h0]; linarith
    have hcmp : x + tent (x - a) < y + tent (y - a) := by
      rcases le_total y a with hy | hy
      · have hyx : tent (x - a) ≤ tent (y - a) := by
          rw [t_le_a (le_of_lt hx), t_le_a hy]
          exact max_le_max le_rfl (by linarith)
        linarith
      · have hyge : a + 1 ≤ y + tent (y - a) := by
          rcases le_total y (a + 1) with hy2 | hy2
          · rw [t_mid hy hy2]; linarith
          · rw [t_ge hy2]; linarith
        linarith
    linarith
  refine ⟨bz, hxa, ?_⟩
  by_contra hcon
  have hy : a + 1 < y := lt_of_not_ge hcon
  rcases le_total (a + 1) x with hxge | hxlt
  · rw [t_ge hxge, t_ge (le_of_lt hy)] at eq
    linarith
  · have hxle : x + tent (x - a) ≤ a + 1 := by
      rcases le_total a x with hx | hx
      · rw [t_mid hx hxlt]; linarith
      · rw [t_le_a hx]
        rcases le_total 0 (1 - (a - x)) with h0 | h0
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left h0]; linarith
    rw [t_ge (le_of_lt hy)] at eq
    linarith

lemma foldLine (x y a b d : ℝ) (hd : d = 1 ∨ d = -1)
    (eq : x + tent (x-a) * tent b * d = y + tent (y-a) * tent b * d) (ne : x ≠ y) :
    b = 0 ∧ (a ≤ x ∧ x ≤ a+1 ∧ a ≤ y ∧ y ≤ a+1 ∧ d = 1 ∨
      a-1 ≤ x ∧ x ≤ a ∧ a-1 ≤ y ∧ y ≤ a ∧ d = -1) := by
  rcases hd with rfl | rfl
  · simp only [mul_one] at eq
    rcases ne.lt_or_gt with h | h
    · obtain ⟨r,s,t⟩ := flat h eq
      exact ⟨r,.inl ⟨s,by linarith,by linarith,t,rfl⟩⟩
    · obtain ⟨r,s,t⟩ := flat h eq.symm
      exact ⟨r,.inl ⟨by linarith,t,s,by linarith,rfl⟩⟩
  · have rev : -x + tent (-x - -a) * tent b = -y + tent (-y - -a) * tent b := by
      rw [show -x - -a = -(x-a) by ring,show -y - -a = -(y-a) by ring]
      unfold tent at *
      simp only [abs_neg]
      linarith
    rcases ne.lt_or_gt with h | h
    · obtain ⟨r,s,t⟩ := flat (neg_lt_neg h) rev.symm
      exact ⟨r,.inr ⟨by linarith,by linarith,by linarith,by linarith,rfl⟩⟩
    · obtain ⟨r,s,t⟩ := flat (neg_lt_neg h) rev
      exact ⟨r,.inr ⟨by linarith,by linarith,by linarith,by linarith,rfl⟩⟩

def shrink (q p : Pt) (z : Plane) :=
  (z.1 + weight q z * ((p.1:ℝ) - q.1),z.2 + weight q z * ((p.2:ℝ) - q.2))

lemma foldHit (e : Edge) (q p : Pt)
    (side : (q = L e ∧ p = R e) ∨ (q = R e ∧ p = L e))
    (x y : Plane) (ne : x ≠ y) (eq : shrink q p x = shrink q p y) :
    ∃ t, seg e t = x := by
  rcases e with ⟨⟨i,j⟩,d⟩
  cases d
  · have h : q.2 = j ∧ p.2 = j ∧
        (q.1 = i ∧ p.1 = i+1 ∨ q.1 = i+1 ∧ p.1 = i) := by
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [L,R]
    simp only [shrink,weight,Prod.mk.injEq,h.1,h.2.1,
      sub_self,mul_zero,add_zero] at eq
    have hd : (p.1:ℝ) - q.1 = 1 ∨ (p.1:ℝ) - q.1 = -1 := by
      rcases h.2.2 with a | a <;> simp [a.1,a.2]
    have r := eq.1
    rw [← eq.2] at r
    obtain ⟨v,b⟩ := foldLine _ _ _ _ _ hd r (fun h => ne (Prod.ext h eq.2))
    have bounds : (i:ℝ) ≤ x.1 ∧ x.1 ≤ i + 1 := by
      rcases h.2.2 with a | a <;> rw [a.1,a.2] at b <;> push_cast at b <;>
        rcases b with b | b <;> constructor <;> linarith
    exact ⟨⟨x.1-i,by constructor <;> linarith⟩,Prod.ext
      (show (i:ℝ)+(x.1-i) = x.1 by ring) (show (j:ℝ) = x.2 by linarith)⟩
  · have h : q.1 = i ∧ p.1 = i ∧
        (q.2 = j ∧ p.2 = j+1 ∨ q.2 = j+1 ∧ p.2 = j) := by
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [L,R]
    simp only [shrink,weight,Prod.mk.injEq,h.1,h.2.1,
      sub_self,mul_zero,add_zero] at eq
    have hd : (p.2:ℝ) - q.2 = 1 ∨ (p.2:ℝ) - q.2 = -1 := by
      rcases h.2.2 with a | a <;> simp [a.1,a.2]
    have r := eq.2
    rw [← eq.1,mul_comm (tent (x.1-i)) (tent (x.2-q.2)),
      mul_comm (tent (x.1-i)) (tent (y.2-q.2))] at r
    obtain ⟨v,b⟩ := foldLine _ _ _ _ _ hd r (fun h => ne (Prod.ext eq.1 h))
    have bounds : (j:ℝ) ≤ x.2 ∧ x.2 ≤ j + 1 := by
      rcases h.2.2 with a | a <;> rw [a.1,a.2] at b <;> push_cast at b <;>
        rcases b with b | b <;> constructor <;> linarith
    exact ⟨⟨x.2-j,by constructor <;> linarith⟩,Prod.ext
      (show (i:ℝ) = x.1 by linarith) (show (j:ℝ)+(x.2-j) = x.2 by ring)⟩

lemma trich (t : unitInterval) : t = 0 ∨ t = 1 ∨ Mid t := by
  rcases lt_or_eq_of_le t.property.1 with h | h
  · rcases lt_or_eq_of_le t.property.2 with k | k
    · exact .inr (.inr ⟨h,k⟩)
    · exact .inr (.inl (Subtype.ext k))
  · exact .inl (Subtype.ext h.symm)

variable {n : ℕ} (c : Pt → Fin n) (root : Fin n → Pt)

inductive Grown : Set Pt → Prop
  | base : Grown (Set.range root)
  | more {K : Set Pt} (h : Grown K) (e : Edge) (p q : Pt)
      (hp : p ∈ K) (hq : q ∉ K) (same : c p = c q)
      (side : (q = L e ∧ p = R e) ∨ (q = R e ∧ p = L e)) :
      Grown (insert q K)

def Free (K : Set Pt) (x : Plane) :=
  (∀ q ∈ K, x = point q → q ∈ Set.range root) ∧
  (∀ e, L e ∈ K → R e ∈ K → c (L e) = c (R e) → ∀ t, Mid t → x ≠ seg e t)

lemma collapse (hr : ∀ i, c (root i) = i) {K : Set Pt} (h : Grown c root K) :
    Set.range root ⊆ K ∧ ∃ f : Plane → Plane, Continuous f ∧
      (∀ p ∈ K, f (point p) = point (root (c p))) ∧ Set.InjOn f {x | Free c root K x} := by
  induction h with
  | base =>
    refine ⟨Set.Subset.rfl,id,continuous_id,?_,Set.injOn_id _⟩
    rintro _ ⟨i,rfl⟩
    simp [hr]
  | @more K h e p q hp hq same side ih =>
    obtain ⟨sub,f,hf,fix,inj⟩ := ih
    let g := shrink q p
    have const (x) (hw : weight q x = 0) : g x = x := by simp [g,shrink,hw]
    have move : g (point q) = point p := by
      simp [g,shrink,weight,tent,point]
    have old (z) (hz : z ∈ K) : g (point z) = point z :=
      const _ (fixPoint _ _ (by rintro rfl; contradiction))
    have both : L e ∈ insert q K ∧ R e ∈ insert q K ∧ c (L e) = c (R e) := by
      rcases side with ⟨l,r⟩ | ⟨r,l⟩ <;> rw [← l,← r] <;> simp [hp,same]
    have avoids (x) (hx : Free c root (insert q K) x) (y : Plane) (ne : x ≠ y)
        (eq : g x = g y) : x = point p := by
      obtain ⟨t,rfl⟩ := foldHit e q p side x y ne eq
      have nq : seg e t ≠ point q := fun he => hq (sub (hx.1 q (by simp) he))
      rcases trich t with rfl | rfl | ht
      · rw [seg0] at nq ⊢
        rcases side with ⟨l,r⟩ | ⟨r,l⟩
        · exact (nq (congrArg point l.symm)).elim
        · rw [l]
      · rw [seg1] at nq ⊢
        rcases side with ⟨l,r⟩ | ⟨r,l⟩
        · rw [r]
        · exact (nq (congrArg point r.symm)).elim
      · exact (hx.2 e both.1 both.2.1 both.2.2 t ht rfl).elim
    have pull (x) (hx : Free c root (insert q K) x) (y) (hy : g y = y) (eq : g x = y) : x = y := by
      by_contra ne
      have a := avoids x hx y ne (eq.trans hy.symm)
      rw [a,old p hp] at eq
      exact ne (a.trans eq)
    have good (x) (hx : Free c root (insert q K) x) : Free c root K (g x) := by
      constructor
      · intro z hz he
        exact hx.1 z (Set.mem_insert_of_mem _ hz) (pull x hx _ (old z hz) he)
      · intro d a b he t ht eq
        have fixed := const _ (fixSeg q d (fun h => hq (h ▸ a)) (fun h => hq (h ▸ b)) t)
        exact hx.2 d (Set.mem_insert_of_mem _ a) (Set.mem_insert_of_mem _ b) he t ht
          (pull x hx _ fixed eq)
    refine ⟨sub.trans (Set.subset_insert _ _),f ∘ g,hf.comp ?_,?_,?_⟩
    · unfold g shrink weight tent
      fun_prop
    · intro z hz
      change f (g (point z)) = _
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · rw [move,fix p hp,same]
      · rw [old z h,fix z h]
    · intro x hx y hy eq
      have e' : g x = g y := inj (good _ hx) (good _ hy) eq
      by_contra ne
      have a1 := avoids x hx y ne e'
      have a2 := avoids y hy x (fun h => ne h.symm) e'.symm
      exact ne (a1.trans a2.symm)

lemma enlarge (hr : ∀ i, c (root i) = i)
    (conn : ∀ x y, c x = c y → Joins L R (fun e => c (L e) = c (R e)) x y)
    (U : Finset Pt) : ∃ K, Grown c root K ∧ ∀ p ∈ U, p ∈ K := by
  induction U using Finset.induction_on with
  | empty => exact ⟨_,.base,by simp⟩
  | @insert z U _ ih =>
    obtain ⟨K,hK,sub⟩ := ih
    let S (x : Pt) := ∃ J, Grown c root J ∧ K ⊆ J ∧ x ∈ J
    have step (e) (p q) (same : c p = c q)
        (side : (q = L e ∧ p = R e) ∨ (q = R e ∧ p = L e)) (sp : S p) : S q := by
      obtain ⟨J,hJ,sj,hp⟩ := sp
      by_cases hq : q ∈ J
      · exact ⟨J,hJ,sj,hq⟩
      · exact ⟨_,.more hJ e p q hp hq same side,sj.trans (Set.subset_insert _ _),by simp⟩
    have hz : S z := conn _ _ (hr (c z)) S (fun e h =>
      ⟨step e _ _ h (.inr ⟨rfl,rfl⟩),step e _ _ h.symm (.inl ⟨rfl,rfl⟩)⟩)
      ⟨K,hK,Set.Subset.rfl,(collapse c root hr hK).1 ⟨_,rfl⟩⟩
    obtain ⟨J,hJ,sj,zj⟩ := hz
    refine ⟨J,hJ,fun p hp => ?_⟩
    rcases mem_insert.mp hp with rfl | h
    · exact zj
    · exact sj (sub p h)

lemma point_inj : Function.Injective point := by
  intro p q h
  simpa [point,Prod.ext_iff] using h

lemma draw (sur : Function.Surjective c)
    (conn : ∀ x y, c x = c y → Joins L R (fun e => c (L e) = c (R e)) x y)
    (gate : Fin m → Edge) :
    ∃ D : SimpleGraph (Fin n), IsPlanar D ∧
      ∀ i, c (L (gate i)) = c (R (gate i)) ∨ D.Adj (c (L (gate i))) (c (R (gate i))) := by
  choose r hr using sur
  let U := univ.image (L ∘ gate) ∪ univ.image (R ∘ gate)
  obtain ⟨K,hK,hU⟩ := enlarge c r hr conn U
  obtain ⟨sub,f,hf,fix,inj⟩ := collapse c r hr hK
  let pair (e : Edge) := s(c (L e),c (R e))
  let D := fromEdgeSet (Set.range (pair ∘ gate))
  refine ⟨D,?_,fun i => or_iff_not_imp_left.mpr (fun ne =>
    show (pair ∘ gate) i ∈ Set.range (pair ∘ gate) ∧ _ ≠ _ from ⟨⟨i,rfl⟩,ne⟩)⟩
  have ex (a : D.edgeSet) : ∃ e, pair e = a.val ∧ L e ∈ K ∧ R e ∈ K ∧ c (L e) ≠ c (R e) := by
    have h : a.val ∈ (fromEdgeSet (Set.range (pair ∘ gate))).edgeSet := a.property
    have h' : a.val ∈ Set.range (pair ∘ gate) \ Sym2.diagSet :=
      edgeSet_fromEdgeSet (s := Set.range (pair ∘ gate)) ▸ a.property
    obtain ⟨i,hi⟩ := h'.1
    refine ⟨gate i,hi,hU _ (mem_union_left _ (mem_image_of_mem (L ∘ gate) (mem_univ i))),
      hU _ (mem_union_right _ (mem_image_of_mem (R ∘ gate) (mem_univ i))),fun eq => ?_⟩
    exact h'.2 (by
      rw [← hi, Sym2.mem_diagSet]
      change Sym2.IsDiag s(c (L (gate i)), c (R (gate i)))
      rw [Sym2.mk_isDiag_iff]
      exact eq)
  choose g eq hl hrr ne using ex
  let arc (a : D.edgeSet) : C(unitInterval,Plane) :=
    ⟨fun t => f (seg (g a) t),hf.comp (by unfold seg; split <;> fun_prop)⟩
  let pos (i) := point (r i)
  have ip : Function.Injective pos := point_inj.comp (show Function.LeftInverse c r from hr).injective
  have mid (a : D.edgeSet) (t) (ht : Mid t) : Free c r K (seg (g a) t) := by
    refine ⟨fun p _ h => (seg_ne _ _ ht _ h).elim,?_⟩
    intro d _ _ same u hu h
    exact ne a ((uniqueSeg _ _ _ _ ht hu h).symm ▸ same)
  have avoid (a : D.edgeSet) (t) (ht : Mid t) (v) : arc a t ≠ pos v := by
    intro h
    have free : Free c r K (point (r v)) := by
      refine ⟨fun q _ he => ⟨v,point_inj he⟩,fun e _ _ _ u hu he => seg_ne e u hu _ he.symm⟩
    have fixed : f (point (r v)) = pos v := by rw [fix _ (sub ⟨v,rfl⟩),hr]
    exact seg_ne _ _ ht _ (inj (mid a t ht) free (h.trans fixed.symm))
  have left (a) : arc a 0 = pos (c (L (g a))) := by
    change f (seg _ 0) = _
    rw [seg0,fix _ (hl a)]
  have right (a) : arc a 1 = pos (c (R (g a))) := by
    change f (seg _ 1) = _
    rw [seg1,fix _ (hrr a)]
  refine ⟨pos,arc,ip,?_,?_,avoid,?_⟩
  · intro a t u h
    have diff : arc a 0 ≠ arc a 1 := by rw [left,right]; exact ip.ne (ne a)
    rcases trich t with rfl | rfl | ht <;> rcases trich u with rfl | rfl | hu
    · rfl
    · exact (diff h).elim
    · exact (avoid a u hu _ (h.symm.trans (left a))).elim
    · exact (diff h.symm).elim
    · rfl
    · exact (avoid a u hu _ (h.symm.trans (right a))).elim
    · exact (avoid a t ht _ (h.trans (left a))).elim
    · exact (avoid a t ht _ (h.trans (right a))).elim
    · have e := inj (mid a t ht) (mid a u hu) h
      apply Subtype.ext
      unfold seg at e
      split at e <;> simpa using e
  · intro a
    rw [left,right,← eq a]
    rfl
  · intro a b h t u ht hu he
    have e := uniqueSeg _ _ _ _ ht hu (inj (mid a t ht) (mid b u hu) he)
    apply h
    apply Subtype.ext
    rw [← eq,← eq,e]

lemma finish {k : ℕ} (M : Model G m) (hg : ((4*k : ℕ) : ℕ∞) ≤ G.egirth) :
    ∃ (n m : ℕ) (D : SimpleGraph (Fin n)) (s t : Fin m → V) (l r : Fin m → Fin n),
      IsPlanar D ∧ (∀ e, l e = r e ∨ D.Adj (l e) (r e)) ∧
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) ∧
      (∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u)) ∧
      ∃ (P : V → Fin m → ℤ) (C : Fin m → Fin n → ℤ), ∀ i j,
        (if i = j then (1 : ℤ) else 0) =
          (P (s i) j - P (t i) j) + (C i (l j) - C i (r j)) := by
  obtain ⟨P,hP⟩ := paths M.s M.t
  let Z (i j : Fin m) : ℤ := (if i = j then 1 else 0) - (P (M.s i) j - P (M.t i) j)
  have bal (i) (f : V → ℤ) : ∑ j, Z i j * (f (M.s j) - f (M.t j)) = 0 := by
    unfold Z
    simp_rw [show ∀ j, ((if i = j then (1:ℤ) else 0) - (P (M.s i) j - P (M.t i) j)) *
      (f (M.s j) - f (M.t j)) = (if i = j then (1:ℤ) else 0) * (f (M.s j) - f (M.t j)) -
      (P (M.s i) j - P (M.t i) j) * (f (M.s j) - f (M.t j)) from fun j => sub_mul _ _ _]
    rw [sum_sub_distrib,hP]
    simp [ite_mul]
  obtain ⟨T,⟨allow,ga,hZ⟩,minimal⟩ := M.minimal Z (M.liftGrid Z bal)
  obtain ⟨n,c,sur,hc⟩ := faces T
  have outside (e) (he : e ∉ T) : c (L e) = c (R e) :=
    (hc _ _).mpr (fun S hs => (hs e he).mp)
  have conn (x y) (h : c x = c y) : Joins L R (fun e => c (L e) = c (R e)) x y :=
    fun S hs => (hc x y).mp h S (fun e he => hs e (outside e he))
  obtain ⟨D,hD,hd⟩ := draw c sur conn M.gate
  let l (j) := c (L (M.gate j))
  let r (j) := c (R (M.gate j))
  refine ⟨n,m,D,M.s,M.t,l,r,hD,hd,?_,?_,?_⟩
  · intro S non all
    let C (p) : ℤ := if c p ∈ S then 1 else 0
    have supp (e) (he : e ∉ T) : grad C e = 0 := by simp [grad,C,outside e he]
    have ex : ∃ i, grad C (M.gate i) ≠ 0 := by
      by_contra! zero
      have unit (e) : grad C e = 0 ∨ IsUnit (grad C e) := by
        unfold grad C
        split_ifs <;> simp
      have vanish := minimal C supp zero unit
      obtain ⟨v,hv⟩ := non
      obtain ⟨p,hp⟩ := sur v
      apply all
      apply eq_univ_of_forall
      intro i
      obtain ⟨q,hq⟩ := sur i
      have one : C q = 1 := full p q (fun z => C z = 1)
        (fun e _ => by rw [show C (L e) = C (R e) from sub_eq_zero.mp (vanish e)])
        (by simp [C,hp,hv])
      simpa [C,hq] using one
    obtain ⟨i,hi⟩ := ex
    refine (M.size hg (fun j => grad C (M.gate j)) (M.push T allow ga C supp) i hi).trans ?_
    rw [card_filter]
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    change (if ((if l j ∈ S then (1:ℤ) else 0) - (if r j ∈ S then 1 else 0)) ≠ 0 then 1 else 0) = _
    by_cases a : l j ∈ S <;> by_cases b : r j ∈ S <;> simp [a,b]
  · intro u v h
    obtain ⟨i,hi⟩ := M.idx.surjective ⟨s(u,v), h⟩
    exact ⟨i,Sym2.eq_iff.mp ((M.hit i).trans (congrArg Subtype.val hi))⟩
  · choose g support eq using hZ
    choose rep hr using sur
    have factor (i p) : g i (rep (c p)) = g i p := by
      refine (hc p _).mp (hr (c p)).symm (fun q => g i q = g i p) ?_ rfl
      intro e he
      rw [show g i (L e) = g i (R e) from sub_eq_zero.mp (support i e he)]
    refine ⟨P,fun i v => g i (rep v),fun i j => ?_⟩
    change (if i = j then (1:ℤ) else 0) =
      (P (M.s i) j - P (M.t i) j) +
        (g i (rep (c (L (M.gate j)))) - g i (rep (c (R (M.gate j)))))
    rw [factor, factor]
    change _ = (P (M.s i) j - P (M.t i) j) + grad (g i) (M.gate j)
    rw [eq]
    unfold Z
    ring

end
end SquareDual
end

theorem OMA.solution : OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2.H1 := by
  intro k _ V _ G hp hg hn
  have : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    exact hn (SimpleGraph.Colorable.of_isEmpty 2)
  obtain ⟨m,⟨M⟩⟩ := SquareDual.model G hp
  exact SquareDual.finish M hg
