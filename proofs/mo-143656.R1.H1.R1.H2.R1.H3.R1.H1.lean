import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1_H3_R1

-- Credit: @sashaMSU
-- Cubic case of Brooks' theorem. Maximize the connected part left at the
-- centre of an induced two-edge path after removing its endpoints.
open Finset
namespace CubicCritical
variable {n : ℕ}
abbrev Good (E : Fin n → Fin n → Prop) (T : Finset (Fin n)) (c : Fin n → Fin 3) :=
  (T : Set (Fin n)).Pairwise (fun x y => E x y → c x ≠ c y)

structure Graph (n : ℕ) where
  R : Finset (Fin n)
  E : Fin n → Fin n → Prop
  sym : ∀ x y, E x y → E y x
  degree : ∀ v ∈ R, ∃ N : Finset (Fin n), N.card = 3 ∧ ∀ z, z ∈ N ↔ z ∈ R ∧ z ≠ v ∧ E v z
  crit : ∀ w ∈ R, ∃ d, Good E (R.erase w) d
  bad : ¬ ∃ d, Good E R d

namespace Graph
variable (G : Graph n)

/-- A cut avoiding a single vertex would let us paste two colourings. -/
lemma spread (w : Fin n) (S : Fin n → Prop)
    (step : ∀ u ∈ G.R, u ≠ w → S u → ∀ t ∈ G.R, t ≠ w → G.E u t → S t)
    {x : Fin n} (hx : x ∈ G.R) (xw : x ≠ w) (sx : S x)
    {y : Fin n} (hy : y ∈ G.R) (yw : y ≠ w) : S y := by
  classical
  by_contra sy
  obtain ⟨c,hc⟩ := G.crit y hy
  obtain ⟨d,hd⟩ := G.crit x hx
  let e := Equiv.swap (d w) (c w)
  let f := fun u => if S u then c u else e (d u)
  have L (u) (h : S u ∨ u = w) : f u = c u := by
    rcases h with hu | rfl
    · simp [f,hu]
    · simp [f,e]
  have M (u) (h : ¬ S u ∨ u = w) : f u = e (d u) := by
    rcases h with hu | rfl
    · simp [f,hu]
    · simp [f,e]
  apply G.bad
  refine ⟨f,fun {u} hu {t} ht ne h => ?_⟩
  have cases : ((S u ∨ u = w) ∧ (S t ∨ t = w)) ∨
      ((¬ S u ∨ u = w) ∧ (¬ S t ∨ t = w)) := by
    by_cases su : S u
    · by_cases uw : u = w
      · by_cases st : S t
        · exact .inl ⟨.inl su,.inl st⟩
        · exact .inr ⟨.inr uw,.inl st⟩
      exact .inl ⟨.inl su,or_iff_not_imp_right.mpr fun tw => step u hu uw su t ht tw h⟩
    by_cases tw : t = w
    · exact .inr ⟨.inl su,.inr tw⟩
    by_cases st : S t
    · exact .inl ⟨or_iff_not_imp_right.mpr fun uw => step t ht tw st u hu uw (G.sym _ _ h),.inl st⟩
    exact .inr ⟨.inl su,.inl st⟩
  rcases cases with ⟨a,b⟩ | ⟨a,b⟩
  · rw [L u a,L t b]
    have ny (z) (l : S z ∨ z = w) : z ≠ y := by rintro rfl; exact l.elim sy yw
    exact hc (mem_erase.mpr ⟨ny _ a,hu⟩) (mem_erase.mpr ⟨ny _ b,ht⟩) ne h
  · rw [M u a,M t b]
    have nx (z) (l : ¬ S z ∨ z = w) : z ≠ x := by rintro rfl; exact l.elim (· sx) xw
    exact e.injective.ne (hd (mem_erase.mpr ⟨nx _ a,hu⟩) (mem_erase.mpr ⟨nx _ b,ht⟩) ne h)

def Conn (v : Fin n) (C : Finset (Fin n)) :=
  ∀ S : Fin n → Prop, S v → (∀ x ∈ C, S x → ∀ y ∈ C, G.E x y → S y) → ∀ y ∈ C, S y

def Fork (v a b : Fin n) :=
  v ∈ G.R ∧ a ∈ G.R ∧ b ∈ G.R ∧ a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ G.E v a ∧ G.E v b ∧ ¬ G.E a b

def Candidate (C : Finset (Fin n)) :=
  C ⊆ G.R ∧ ∃ v a b, G.Fork v a b ∧ v ∈ C ∧ a ∉ C ∧ b ∉ C ∧ G.Conn v C

lemma swapFork {C : Finset (Fin n)} {v a b d : Fin n} (sub : C ⊆ G.R)
    (F : G.Fork v a b) (vc : v ∈ C) (ac : a ∉ C) (bc : b ∉ C)
    (closed : ∀ x ∈ C, ∀ y ∈ G.R, G.E x y → y ≠ a → y ≠ b → y ∈ C)
    (maxi : ∀ U, G.Candidate U → U.card ≤ C.card)
    (dr : d ∈ G.R) (dc : d ∉ C) (da : d ≠ a) (db : d ≠ b)
    (p : Fin n) (pc : p ∈ C) (pv : p ≠ v) : ¬ G.E a p := by
  classical
  intro ap
  obtain ⟨vr,ar,br,av,bv,ab,va,vb,_⟩ := F
  have out : ∃ q ∈ G.R, q ∉ C ∧ q ≠ a ∧ q ≠ b ∧ G.E a q := by
    by_contra h
    have step : ∀ u ∈ G.R, u ≠ b → (u ∈ C ∨ u = a) →
        ∀ t ∈ G.R, t ≠ b → G.E u t → t ∈ C ∨ t = a := by
      intro u _ _ hu t tr tb e
      by_cases ta : t = a
      · exact .inr ta
      rcases hu with cu | rfl
      · exact .inl (closed u cu t tr e ta tb)
      · exact .inl (by by_contra tc; exact h ⟨t,tr,tc,ta,tb,e⟩)
    exact (G.spread b _ step vr (Ne.symm bv) (.inl vc) dr db).elim dc da
  obtain ⟨q,qr,qc,qa,qb,aq⟩ := out
  have pa : p ≠ a := fun e => ac (e ▸ pc)
  have pb : p ≠ b := fun e => bc (e ▸ pc)
  let U := insert a (insert b (C.erase p))
  have inU (x) (xc : x ∈ C) (xp : x ≠ p) : x ∈ U :=
    mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨xp,xc⟩))
  have au : a ∈ U := mem_insert_self _ _
  have bu : b ∈ U := mem_insert_of_mem (mem_insert_self _ _)
  have vu := inU v vc pv.symm
  have conn : G.Conn a U := by
    intro S sa step y yu
    have sv := step a au sa v vu (G.sym _ _ va)
    have sb := step v vu sv b bu vb
    have prop : ∀ x ∈ G.R, x ≠ p → (x ∉ U ∨ S x) →
        ∀ z ∈ G.R, z ≠ p → G.E x z → z ∉ U ∨ S z := by
      intro x xr xp hx z _ zp e
      by_cases zu : z ∈ U
      · right
        by_cases xu : x ∈ U
        · exact step x xu (hx.resolve_left (not_not.mpr xu)) z zu e
        rcases mem_insert.mp zu with rfl | hz
        · exact sa
        rcases mem_insert.mp hz with rfl | hz
        · exact sb
        have xa : x ≠ a := fun h => xu (h.symm ▸ au)
        have xb : x ≠ b := fun h => xu (h.symm ▸ bu)
        exact (xu (inU x (closed z (mem_erase.mp hz).2 x xr (G.sym _ _ e) xa xb) xp)).elim
      exact .inl zu
    rcases mem_insert.mp yu with rfl | hy
    · exact sa
    rcases mem_insert.mp hy with rfl | hy
    · exact sb
    exact (G.spread p _ prop vr pv.symm (.inr sv) (sub (mem_erase.mp hy).2)
      (mem_erase.mp hy).1).resolve_left (not_not.mpr yu)
  have h : G.Candidate U := by
    refine ⟨insert_subset ar (insert_subset br (Subset.trans (erase_subset _ _) sub)),
      a,p,q,⟨ar,sub pc,qr,pa,qa,fun h => qc (h ▸ pc),ap,aq,
        fun e => qc (closed p pc q qr e qa qb)⟩,au,?_,?_,conn⟩
    · simp [U,pa,pb]
    · simp [U,qa,qb,qc]
  have l := maxi U h
  have na : a ∉ insert b (C.erase p) := by simp [ab,ac]
  have nb : b ∉ C.erase p := by simp [bc]
  unfold U at l
  rw [card_insert_of_notMem na,card_insert_of_notMem nb,card_erase_of_mem pc] at l
  omega

lemma maximal {i j k : Fin n} (f : G.Fork i j k) :
    ∃ v a b, ∃ (C : Finset (Fin n)), G.Fork v a b ∧ v ∈ C ∧ a ∉ C ∧ b ∉ C ∧ C ⊆ G.R ∧
      G.Conn v C ∧ ∀ x ∈ G.R, x ≠ a → x ≠ b → x ∈ C := by
  classical
  have one : G.Candidate {i} := by
    refine ⟨singleton_subset_iff.mpr f.1,i,j,k,f,mem_singleton_self _,
      mt mem_singleton.mp f.2.2.2.1,mt mem_singleton.mp f.2.2.2.2.1,?_⟩
    intro S si _ x hx
    rwa [mem_singleton.mp hx]
  obtain ⟨C,hC,hm⟩ := exists_max_image (G.R.powerset.filter G.Candidate) card
    ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr one.1,one⟩⟩
  have maxi (U) (h : G.Candidate U) := hm U (mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩)
  obtain ⟨sub,v,a,b,F,vc,ac,bc,conn⟩ := (mem_filter.mp hC).2
  refine ⟨v,a,b,C,F,vc,ac,bc,sub,conn,?_⟩
  have closed (x) (xc : x ∈ C) (y) (yr : y ∈ G.R) (e : G.E x y) (ya : y ≠ a) (yb : y ≠ b) :
      y ∈ C := by
    by_contra yc
    have cand : G.Candidate (insert y C) := by
      refine ⟨insert_subset yr sub,v,a,b,F,mem_insert_of_mem vc,
        by simp [ya.symm,ac],by simp [yb.symm,bc],?_⟩
      intro S sv step z hz
      have all := conn S sv (fun u hu su t ht => step u (mem_insert_of_mem hu) su t
        (mem_insert_of_mem ht))
      rcases mem_insert.mp hz with rfl | zc
      · exact step x (mem_insert_of_mem xc) (all x xc) z (mem_insert_self _ _) e
      exact all z zc
    have l := maxi _ cand
    rw [card_insert_of_notMem yc] at l
    omega
  intro d dr da db
  by_contra dc
  have A := G.swapFork sub F vc ac bc closed maxi dr dc da db
  obtain ⟨vr,ar,br,av,bv,ab,va,vb,nab⟩ := F
  have B := G.swapFork sub (v:=v) (a:=b) (b:=a)
    ⟨vr,br,ar,bv,av,ab.symm,vb,va,fun e => nab (G.sym _ _ e)⟩ vc bc ac
    (fun x hx y hy e yb ya => closed x hx y hy e ya yb) maxi dr dc db da
  have step : ∀ x ∈ G.R, x ≠ v → x ∈ C → ∀ y ∈ G.R, y ≠ v → G.E x y → y ∈ C := by
    intro x _ xv xc y yr _ e
    exact closed x xc y yr e (fun h => A x xc xv (h ▸ G.sym _ _ e))
      (fun h => B x xc xv (h ▸ G.sym _ _ e))
  obtain ⟨N,hn,ne⟩ := G.degree v vr
  have l : N ⊆ {a,b} := by
    intro z hz
    obtain ⟨zr,zv,e⟩ := (ne z).mp hz
    by_cases za : z = a
    · simp [za]
    by_cases zb : z = b
    · simp [zb]
    exact (ac (G.spread v (· ∈ C) step zr zv (closed v vc z zr e za zb) ar av)).elim
  have h := card_le_card l
  simp [ab,hn] at h

lemma extend (T : Finset (Fin n)) (sub : T ⊆ G.R) (c : Fin n → Fin 3) (hc : Good G.E T c)
    (v) (vr : v ∈ G.R)
    (free : (∃ w ∈ G.R, w ≠ v ∧ G.E v w ∧ w ∉ T) ∨
      ∃ a b, G.Fork v a b ∧ c a = c b) :
    ∃ d, Good G.E (insert v T) d ∧ ∀ x, x ≠ v → d x = c x := by
  obtain ⟨N,hn,ne⟩ := G.degree v vr
  have small : ((N ∩ T).image c).card < (univ : Finset (Fin 3)).card := by
    by_contra! h
    rw [card_univ,Fintype.card_fin] at h
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := N) (s₂ := T))
      (hn.le.trans (h.trans card_image_le))
    rw [eq] at h
    rcases free with ⟨w,wr,wv,e,wt⟩ | ⟨a,b,⟨_,ar,br,av,bv,ab,va,vb,_⟩,cab⟩
    · have l : w ∈ N ∩ T := eq.symm ▸ (show w ∈ N from (ne w).mpr ⟨wr,wv,e⟩)
      exact wt (mem_inter.mp l).2
    · have inj : Set.InjOn c ↑N := card_image_iff.mp
        (le_antisymm card_image_le (hn.le.trans h))
      exact ab (inj ((ne a).mpr ⟨ar,av,va⟩) ((ne b).mpr ⟨br,bv,vb⟩) cab)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card small
  let d := fun x => if x = v then i else c x
  have same (x) (hx : x ≠ v) : d x = c x := if_neg hx
  have diff (x) (xt : x ∈ T) (xv : x ≠ v) (e : G.E v x) (xr : x ∈ G.R) : d v ≠ d x := by
    rw [same _ xv,show d v = i from if_pos rfl]
    intro h
    exact hi (mem_image.mpr ⟨x,mem_inter.mpr ⟨(ne x).mpr ⟨xr,xv,e⟩,xt⟩,h.symm⟩)
  refine ⟨d,?_,same⟩
  intro x hx y hy xy e
  by_cases xv : x = v
  · subst x
    have yt := (mem_insert.mp hy).resolve_left xy.symm
    exact diff _ yt xy.symm e (sub yt)
  have xt := (mem_insert.mp hx).resolve_left xv
  by_cases yv : y = v
  · subst y
    exact (diff _ xt xy (G.sym _ _ e) (sub xt)).symm
  rw [same _ xv,same _ yv]
  exact hc xt ((mem_insert.mp hy).resolve_left yv) xy e

lemma noFork {i j k : Fin n} (f : G.Fork i j k) : False := by
  classical
  obtain ⟨v,a,b,C,F,vc,ac,bc,sub,conn,all⟩ := G.maximal f
  have nab := F.2.2.2.2.2.2.2.2
  have paint (m : ℕ) (U : Finset (Fin n)) (uc : U ⊆ C) (vu : v ∈ U)
      (size : C.card ≤ U.card + m) : ∃ c, Good G.E (G.R \ U) c ∧ c a = c b := by
    induction m generalizing U
    all_goals
      by_cases cover : C ⊆ U
      · have cases (x) (hx : x ∈ G.R \ U) : x = a ∨ x = b := by
          by_contra h
          exact (mem_sdiff.mp hx).2 (cover (all x (mem_sdiff.mp hx).1
            (fun e => h (.inl e)) (fun e => h (.inr e))))
        refine ⟨fun _ => 0,?_,rfl⟩
        intro x hx y hy xy e
        rcases cases x hx with rfl | rfl <;> rcases cases y hy with rfl | rfl
        · exact (xy rfl).elim
        · exact (nab e).elim
        · exact (nab (G.sym _ _ e)).elim
        · exact (xy rfl).elim
    · exact (cover (eq_of_subset_of_card_le uc (by omega)).symm.subset).elim
    · rename_i m ih
      have edge : ∃ x ∈ U, ∃ y ∈ C, y ∉ U ∧ G.E x y := by
        by_contra h
        apply cover
        intro z zc
        exact conn (· ∈ U) vu (fun x _ xu y yc e => by
          by_contra yu
          exact h ⟨x,xu,y,yc,yu,e⟩) z zc
      obtain ⟨x,xu,y,yc,yu,e⟩ := edge
      obtain ⟨c,hc,cab⟩ := ih (insert y U) (insert_subset yc uc) (mem_insert_of_mem vu)
        (by rw [card_insert_of_notMem yu]; omega)
      obtain ⟨d,hd,same⟩ := G.extend _ sdiff_subset c hc y (sub yc)
        (.inl ⟨x,sub (uc xu),fun h => yu (h ▸ xu),G.sym _ _ e,
          fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem xu)⟩)
      refine ⟨d,?_,by rw [same a (fun h => ac (h.symm ▸ yc)),same b (fun h => bc (h.symm ▸ yc)),cab]⟩
      apply hd.mono
      intro z hz
      change z ∈ insert y (G.R \ insert y U)
      by_cases zy : z = y
      · simp [zy]
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h =>
        (mem_sdiff.mp hz).2 ((mem_insert.mp h).resolve_left zy)⟩)
  obtain ⟨c,hc,cab⟩ := paint C.card {v} (singleton_subset_iff.mpr vc)
    (mem_singleton_self _) (Nat.le_add_left _ _)
  obtain ⟨d,hd,_⟩ := G.extend _ sdiff_subset c hc v F.1 (.inr ⟨a,b,F,cab⟩)
  apply G.bad
  refine ⟨d,hd.mono ?_⟩
  intro z hz
  change z ∈ insert v (G.R \ {v})
  by_cases zv : z = v
  · simp [zv]
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨hz,mt mem_singleton.mp zv⟩)

lemma complete (x) (xr : x ∈ G.R) (y) (yr : y ∈ G.R) (xy : x ≠ y) : G.E x y := by
  obtain ⟨N,hn,ne⟩ := G.degree x xr
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨zr,zx,e⟩ := (ne z).mp hz
  refine G.spread x (G.E x) ?_ zr zx e yr xy.symm
  intro u ur ux xu t tr tx ut
  by_cases tu : t = u
  · exact tu.symm ▸ xu
  by_contra h
  exact G.noFork (i:=u) (j:=x) (k:=t)
    ⟨ur,xr,tr,ux.symm,tu,tx.symm,G.sym _ _ xu,ut,h⟩

lemma four (x) (xr : x ∈ G.R) : G.R.card = 4 := by
  obtain ⟨N,hn,ne⟩ := G.degree x xr
  have eq : N = G.R.erase x := by
    ext z
    rw [ne,mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,G.complete _ xr _ h.2 h.1.symm⟩⟩
  rw [eq,card_erase_of_mem xr] at hn
  omega
end Graph
end CubicCritical

theorem OMA.solution : OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n R E inst sym nonempty deg crit bad
  let G : CubicCritical.Graph n := ⟨R,E,sym,fun v hv =>
    ⟨_,deg v hv,fun _ => mem_filter⟩,crit,bad⟩
  obtain ⟨x,hx⟩ := nonempty
  exact ⟨G.four x hx,G.complete⟩

