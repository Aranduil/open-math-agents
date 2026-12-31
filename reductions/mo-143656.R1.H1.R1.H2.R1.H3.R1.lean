import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1
open scoped BigOperators
open Finset
namespace OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ) (R : Finset (Fin n)) (E : Fin n → Fin n → Prop) [DecidableRel E],
    (∀ x y, E x y → E y x) → R.Nonempty →
    (∀ v∈R, (R.filter (fun z=>z≠v ∧ E v z)).card=3) →
    (∀ w∈R, ∃ d : Fin n → Fin 3,
      ((R.erase w : Finset _) : Set _).Pairwise (fun x y => E x y → d x ≠ d y)) →
    (¬ ∃ d : Fin n → Fin 3, (R : Set _).Pairwise (fun x y => E x y → d x ≠ d y)) →
    R.card=4 ∧ ∀ x∈R,∀ y∈R,x≠y→E x y

def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ T : Finset (Fin (4 * k)),
      let E := fun x y => ∃ i, L i x = L i y
      let N := fun v => T.filter (fun w => w ≠ v ∧ E v w)
      let P := fun v (c : Fin (4 * k) → Fin 6) =>
        ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x ≠ c y)
      let r := fun v (c : Fin (4*k) → Fin 6) a => ((N v).filter (fun w => c w = a)).card
      let S := fun v c => (Finset.univ : Finset (Fin 6)).filter (fun a => r v c a = 1)
      let adv := fun v w (c : Fin (4*k) → Fin 6) x => if x = v then c w else c x
      T.Nonempty →
      (¬ ∃ Q ⊆ T, Q.card = 6 ∧ (Q : Set _).Pairwise E) →
      (∀ v ∈ T, ∃ c, P v c) →
      (∀ v ∈ T, (N v).card = 9) →
      (∀ v ∈ T, ∀ c, P v c → ∀ a, r v c a = 1 ∨ r v c a = 2) →
      (∀ v ∈ T, ∀ c, P v c → ∀ w ∈ N v, c w ∈ S v c → S w (adv v w c) = S v c) →
      (∀ v ∈ T, ∀ c, P v c → ∃ C ⊆ T, v ∈ C ∧ C.card = 4 ∧
        (∀ x∈C,∀ y∈C,x≠y→E x y) ∧
        (∀ x∈C,∀ y∈T,y∉C→E x y→c y∉S v c) ∧
        (∀ x∈C,x=v ∨ c x∈S v c) ∧
        (∀ x∈C,∀ a∉S v c,
          ((N x).filter (fun z=>z∉C ∧ c z=a)).card=2)) → False

theorem main : H1 → H2 → OMA.R_mo_143656_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 k L hreg hinj T
  dsimp only
  intro hne hK hp hd hr hstatic exposed
  classical
  let E : Fin (4*k) → Fin (4*k) → Prop := fun x y => ∃ i, L i x=L i y
  let N := fun v => T.filter (fun w => w≠v ∧ E v w)
  let P := fun v (c : Fin (4*k) → Fin 6) =>
    ((T.erase v : Finset _) : Set _).Pairwise (fun x y => E x y → c x≠c y)
  let r := fun v (c : Fin (4*k) → Fin 6) a => ((N v).filter (fun w=>c w=a)).card
  let S := fun v c => (univ : Finset (Fin 6)).filter (fun a=>r v c a=1)
  let adv := fun v w (c : Fin (4*k)→Fin 6) x => if x=v then c w else c x
  have rigid : ∀ v∈T, ∀ c, P v c → ∀ a, r v c a=1 ∨ r v c a=2 := hr
  have sym : ∀ x y, E x y → E y x := by intro x y he; obtain ⟨i,hi⟩:=he; exact ⟨i,hi.symm⟩
  have singleton_count_card : ∀ v∈T, ∀ c, P v c → (S v c).card=3 := by
    intro v hv c hc
    have hsum : (∑ a : Fin 6, r v c a)=9 := by
      have H : (N v).card=∑ a : Fin 6, ((N v).filter (fun w=>c w=a)).card :=
        Finset.card_eq_sum_card_fiberwise (fun w _=>mem_univ (c w))
      exact H.symm.trans (hd v hv)
    have hloc : ∀ a : Fin 6, r v c a+(if r v c a=1 then (1:Nat) else 0)=2 := by
      intro a; rcases rigid v hv c hc a with ha|ha <;> simp [ha]
    have hs : (∑ a : Fin 6, (r v c a+(if r v c a=1 then (1:Nat) else 0)))=12 := by
      simp_rw [hloc]
      decide
    rw [Finset.sum_add_distrib,hsum,Finset.sum_boole] at hs
    change 9+(S v c).card=12 at hs
    omega
  have neighbor_unique : ∀ v w c, w∈N v → c w∈S v c → ∀ z∈N v, c z=c w → z=w := by
    intro v w c hw hs
    have h : r v c (c w)=1 := (mem_filter.mp hs).2
    obtain ⟨u,hu⟩:=Finset.card_eq_one.mp h
    intro z hz hcz
    have hzm : z∈(N v).filter (fun x=>c x=c w) := mem_filter.mpr ⟨hz,hcz⟩
    have hwm : w∈(N v).filter (fun x=>c x=c w) := mem_filter.mpr ⟨hw,rfl⟩
    change (N v).filter (fun x=>c x=c w)={u} at hu
    rw [hu] at hzm hwm
    exact (mem_singleton.mp hzm).trans (mem_singleton.mp hwm).symm
  have proper_advance : ∀ v w c, P v c → w∈N v → c w∈S v c → P w (adv v w c) := by
    intro v w c hpr hw hs x hx y hy hxy e
    change x∈T.erase w at hx
    change y∈T.erase w at hy
    obtain ⟨xw,tx⟩:=mem_erase.mp hx
    obtain ⟨yw,ty⟩:=mem_erase.mp hy
    have uniq:=neighbor_unique v w c hw hs
    by_cases xv : x=v
    · subst x
      have yv : y≠v:=Ne.symm hxy
      simp only [adv,if_neg yv,if_pos rfl]
      intro he; exact yw (uniq y (mem_filter.mpr ⟨ty,yv,e⟩) he.symm)
    · by_cases yv : y=v
      · subst y
        simp only [adv,if_neg xv,if_pos rfl]
        intro he; exact xw (uniq x (mem_filter.mpr ⟨tx,xv,sym x v e⟩) he)
      · simp only [adv,if_neg xv,if_neg yv]
        exact hpr (mem_erase.mpr ⟨xv,tx⟩) (mem_erase.mpr ⟨yv,ty⟩) hxy e
  apply h2 k L hreg hinj T hne hK hp hd hr hstatic
  intro v tv c hc
  change P v c at hc
  have hS := singleton_count_card v tv c hc
  obtain ⟨C,sub,vc,degree,ext,reach,bad⟩:=exposed v tv c hc
  have inside : ∀ w∈C,w=v ∨ c w∈S v c := by
    intro w hw
    obtain ⟨d,hp',hs,hm⟩ := reach w hw
    exact (hm w (sub hw)).2 (Or.inl rfl)
  have crit : ∀ w∈C,∃ f:Fin (4*k)→Fin 3, ((C.erase w : Finset _) : Set _).Pairwise (fun x y => E x y → f x ≠ f y) := by
    intro w hw
    obtain ⟨d,pd,hs,hm⟩ := reach w hw
    let e : {a // a∈S v c} ≃ Fin 3 := Fintype.equivOfCardEq (by simpa using hS)
    let f : Fin (4*k)→Fin 3 := fun x=> if h : d x∈S v c then e ⟨d x,h⟩ else 0
    refine ⟨f,?_⟩
    intro x hx y hy xy exy
    obtain ⟨xw,xc⟩:=mem_erase.mp hx
    obtain ⟨yw,yc⟩:=mem_erase.mp hy
    have dx : d x∈S v c := ((hm x (sub xc)).1 (inside x xc)).resolve_left xw
    have dy : d y∈S v c := ((hm y (sub yc)).1 (inside y yc)).resolve_left yw
    simp only [f,dif_pos dx,dif_pos dy]
    intro eq
    have heq : d x=d y := congrArg Subtype.val (e.injective eq)
    exact pd (mem_erase.mpr ⟨xw,sub xc⟩) (mem_erase.mpr ⟨yw,sub yc⟩) xy exy heq
  obtain ⟨hcard,clique⟩ := h1 (4*k) C E sym ⟨v,vc⟩ degree crit bad
  refine ⟨C,sub,vc,hcard,clique,ext,inside,?_⟩
  intro x xc a na
  by_cases xv : x=v
  · subst x
    have nr := rigid v tv c hc a
    have neq : r v c a≠1 := by intro h; exact na (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h2 : r v c a=2 := nr.resolve_left neq
    have heq : ((N v).filter (fun z=>z∉C∧c z=a))=(N v).filter (fun z=>c z=a) := by
      ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hz,_,hca⟩; exact ⟨hz,hca⟩
      · rintro ⟨hz,hca⟩
        refine ⟨hz,?_,hca⟩
        intro zc
        have zv: z≠v := (mem_filter.mp hz).2.1
        exact na (hca ▸ ((inside z zc).resolve_left zv))
    rw [heq]; exact h2
  · have sx : c x∈S v c := (inside x xc).resolve_left xv
    have nx : x∈N v := mem_filter.mpr ⟨sub xc,xv,clique v vc x xc (Ne.symm xv)⟩
    have hp := proper_advance v x c hc nx sx
    have same : S x (adv v x c)=S v c := by
      exact hstatic v tv c hc x nx sx
    have neq : r x (adv v x c) a≠1 := by
      intro h
      apply na
      change a∈S v c
      rw [←same]
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    have h2 := (rigid x (sub xc) (adv v x c) hp a).resolve_left neq
    have heq : (N x).filter (fun z=>z∉C∧c z=a) =
        (N x).filter (fun z=>adv v x c z=a) := by
      ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hz,zn,hca⟩
        have zv : z≠v := by intro h; subst z; exact zn vc
        exact ⟨hz,by simpa [adv,zv] using hca⟩
      · rintro ⟨hz,hca⟩
        have zv : z≠v := by
          intro h; subst z
          have eq : c x=a := by simpa [adv] using hca
          exact na (eq ▸ sx)
        have eq : c z=a := by simpa [adv,zv] using hca
        have zn : z∉C := by intro zc; exact na (eq ▸ (inside z zc).resolve_left zv)
        exact ⟨hz,zn,eq⟩
    rw [heq]; exact h2


end OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1
