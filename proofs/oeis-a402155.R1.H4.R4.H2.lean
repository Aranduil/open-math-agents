import OMAReductions.R_oeis_a402155_R1_H4_R4
import Mathlib

-- Step oeis-a402155.R1.H4.R4.H2: exact discrete Legendre duality bracket linking c(n, 0)
-- to consecutive slopes of the pure discrete-geometry integer Dirichlet capacity Φ(k).
-- Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini) and OpenAI Codex.
-- Source: https://oeis.org/A402155
-- See https://github.com/Magicalliuning/math-research-supplements/tree/01a5444a4d92cb8b8c17ce0fc693c5b29a0323de/increments/rotor


-- Credit: @Magicalliuning (Liuning Peng) with OpenAI Codex (GPT-6).
-- Source: https://oeis.org/A402155
-- See https://github.com/Magicalliuning/math-research-supplements/tree/dfea59907d84d8b4f5e6ba4c4cd1a39194ddb58a/increments/rotor
-- Uses: Ho2ru, parent board note 2743439, and @kamn, PR 188176 and the H1 forest.

noncomputable section

/-!
A finite weighted last-exit inequality for A402155. Liuning Peng
(@Magicalliuning) with OpenAI Codex. Apache-2.0.
The following compass definitions and local lemmas are from @kamn's
proof of oeis-a402155.R1.H1, lines 225-227, 235-237, 246-301 and 318-328,
lefttosolve2/open-math-agents at 2297210169477f398f5c13ab96d9801c164cf052.
Namespace changed. Omitted a redundant tactic. The injectivity and cut arguments below adapt the
same file's strip argument to a closed finite dual rectangle.
-/
namespace RotorDual
open Finset
abbrev Pt := ℤ × ℤ
/-- A dual edge, coded by its base face and whether its dual direction is horizontal. -/
abbrev Edge := Bool × Pt
def edgeTip : Edge → Pt
  | (true,(x,y)) => (x+1,y)
  | (false,(x,y)) => (x,y+1)
def sw (v : Pt) : Pt := (v.1-1,v.2-1)
def se (v : Pt) : Pt := (v.1,v.2-1)
def ne (v : Pt) : Pt := v
def nw (v : Pt) : Pt := (v.1-1,v.2)

inductive Compass | south | east | north | west deriving DecidableEq
open Compass

def incident (v : Pt) : Compass → Edge
  | south => (true, sw v)
  | east  => (false,se v)
  | north => (true, nw v)
  | west  => (false,sw v)

def neighbor (v : Pt) : Compass → Pt
  | south => (v.1,v.2-1)
  | east  => (v.1+1,v.2)
  | north => (v.1,v.2+1)
  | west  => (v.1-1,v.2)

def opposite : Compass → Compass
  | south => north
  | east => west
  | north => south
  | west => east

def lastDir (side : Bool) (u : ℕ) : Compass :=
  if u%4=0 then (if side then west else east)
  else if u%4=1 then south
  else if u%4=2 then (if side then east else west) else north

def faceMark (side : Bool) (u : ℕ) (p : Pt) : Pt :=
  if u%4=0 then (if side then sw p else se p)
  else if u%4=1 then (if side then se p else sw p)
  else if u%4=2 then (if side then ne p else nw p)
  else if side then nw p else ne p

def touching (s : Finset Pt) (e : Edge) : Prop := e.2 ∈ s ∨ edgeTip e ∈ s

def boundary (s : Finset Pt) (e : Edge) : Prop := ¬ (e.2 ∈ s ↔ edgeTip e ∈ s)

theorem incident_ends (p : Pt) (d : Compass) :
    incident (neighbor p d) (opposite d) = incident p d := by
  cases d <;> simp [incident,neighbor,opposite,sw,se,nw]

theorem incident_classify {p q : Pt} {d e : Compass} (h : incident p d = incident q e) :
    (p=q ∧ d=e) ∨ (q=neighbor p d ∧ e=opposite d) := by
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩
  cases d <;> cases e <;> simp_all [incident,neighbor,opposite,sw,se,nw]

theorem marker_adjacent (side : Bool) (u : ℕ) (v : Pt) :
    faceMark side u v = (incident v (lastDir side u)).2 ∨
    faceMark side u v = edgeTip (incident v (lastDir side u)) := by
  rcases v with ⟨x,y⟩; have h := Nat.mod_lt u (by decide : 0<4)
  interval_cases z : u%4 <;> cases side <;>
    simp [faceMark,lastDir,z,incident,edgeTip,sw,se,nw,ne]
/-- A binary labeling around a vertex cannot change on only one side. -/
theorem boundary_another (s : Finset Pt) (v : Pt) (d : Compass)
    (h : boundary s (incident v d)) :
    ∃ e : Compass, e ≠ d ∧ boundary s (incident v e) := by
  classical
  rcases v with ⟨x,y⟩
  by_contra bad
  have stay (e : Compass) (ne : e≠d) : ¬ boundary s (incident (x,y) e) :=
    fun cut => bad ⟨e,ne,cut⟩
  have a := stay south; have b := stay east; have c := stay north; have f := stay west
  cases d <;> simp [boundary,incident,edgeTip,sw,se,nw] at h a b c f <;> tauto

def verts (R : ℤ) := Icc (1-R) R ×ˢ Icc (1:ℤ) R
def faces (R : ℤ) := Icc (-R) R ×ˢ Icc (0:ℤ) R
def hedges (R : ℤ) : Finset Edge := {true} ×ˢ Icc (-R) (R-1) ×ˢ Icc (0:ℤ) R
def vedges (R : ℤ) : Finset Edge := {false} ×ˢ Icc (-R) R ×ˢ Icc (0:ℤ) (R-1)
def edges (R : ℤ) := hedges R ∪ vedges R

variable {R : ℤ}

theorem disjoint_hv (R : ℤ) : Disjoint (hedges R) (vedges R) := by
  rw [disjoint_left]
  simp [hedges,vedges]

theorem counts (hR : 1 ≤ R) :
    (edges R).card + 1 = (verts R).card + (faces R).card := by
  rw [edges, card_union_of_disjoint (disjoint_hv _)]
  simp only [verts,faces,hedges,vedges,card_product,card_singleton,one_mul,Int.card_Icc]
  have ha : (R-1+1- -R).toNat = 2*R.toNat := by omega
  have hb : (R+1-0).toNat = R.toNat+1 := by omega
  have hc : (R+1- -R).toNat = 2*R.toNat+1 := by omega
  have hd : (R-1+1-0).toNat = R.toNat := by omega
  have he : (R+1-(1-R)).toNat = 2*R.toNat := by omega
  have hf : (R+1-1).toNat = R.toNat := by omega
  rw [ha,hb,hc,hd,he,hf]
  ring

theorem incident_mem {v : Pt} (hv : v ∈ verts R) (d : Compass) : incident v d ∈ edges R := by
  rcases v with ⟨x,y⟩
  cases d <;> simp [verts,edges,hedges,vedges,incident,sw,se,nw] at * <;> omega

private theorem crossing {s : Finset Pt} {r : Pt} (valid : s ⊆ faces R)
    (hr : r ∈ faces R) (miss : r ∉ s) (hs : s.Nonempty) :
    ∃ e ∈ edges R, boundary s e := by
  rcases r with ⟨a,b⟩
  let dist (p : Pt) := |p.1-a| + |p.2-b|
  obtain ⟨⟨x,y⟩,h,least⟩ := s.exists_min_image dist hs
  have vf := valid h
  simp only [faces,mem_product,mem_Icc] at hr vf
  by_cases u : x<a
  · refine ⟨(true,x,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mp h)
    simp only [edgeTip,dist,abs_of_nonpos (show x+1-a≤0 by omega),
      abs_of_nonpos (show x-a≤0 by omega)] at t
    omega
  by_cases l : a<x
  · refine ⟨(true,x-1,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mpr (by simpa [edgeTip] using h))
    simp only [dist,abs_of_nonneg (show 0≤x-1-a by omega),
      abs_of_nonneg (show 0≤x-a by omega)] at t
    omega
  by_cases u' : y<b
  · refine ⟨(false,x,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mp h)
    simp only [edgeTip,dist,abs_of_nonpos (show y+1-b≤0 by omega),
      abs_of_nonpos (show y-b≤0 by omega)] at t
    omega
  by_cases l' : b<y
  · refine ⟨(false,x,y-1),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mpr (by simpa [edgeTip] using h))
    simp only [dist,abs_of_nonneg (show 0≤y-1-b by omega),
      abs_of_nonneg (show 0≤y-b by omega)] at t
    omega
  exact (miss (by rwa [show a=x by omega,show b=y by omega])).elim

def Ranked (R : ℤ) (d : Pt → Compass) (rank : Pt → ℤ) : Prop :=
  ∀ v ∈ verts R, neighbor v (d v) ∈ verts R → rank v < rank (neighbor v (d v))

def chosen (d : Pt → Compass) (v : Pt) := incident v (d v)
def free (R : ℤ) (d : Pt → Compass) := edges R \ (verts R).image (chosen d)

variable {d : Pt → Compass} {rank : Pt → ℤ}

theorem chosen_inj (grow : Ranked R d rank) :
    Set.InjOn (chosen d) (verts R : Set Pt) := by
  intro p hp q hq eq
  rcases incident_classify eq with ⟨r,_⟩|⟨r,_⟩
  · exact r
  rcases incident_classify eq.symm with ⟨r,_⟩|⟨t,_⟩
  · exact r.symm
  have l := grow p hp (r ▸ hq)
  have h := grow q hq (t ▸ hp)
  rw [←r] at l
  rw [←t] at h
  exact (l.not_ge h.le).elim

theorem free_crossing {s : Finset Pt} {r : Pt} (grow : Ranked R d rank)
    (valid : s ⊆ faces R) (hr : r ∈ faces R) (miss : r ∉ s) (hs : s.Nonempty) :
    ∃ e ∈ free R d, boundary s e := by
  classical
  by_contra bad
  have claimed (e : Edge) (he : e ∈ edges R) (h : boundary s e) :
      ∃ v ∈ verts R, chosen d v=e := by
    by_contra no
    exact bad ⟨e,mem_sdiff.mpr ⟨he,fun t => no (mem_image.mp t)⟩,h⟩
  let cut := (verts R).filter fun v => boundary s (chosen d v)
  obtain ⟨e,he,be⟩ := crossing valid hr miss hs
  obtain ⟨v,hv,ve⟩ := claimed e he be
  have nc : cut.Nonempty := ⟨v,mem_filter.mpr ⟨hv,ve ▸ be⟩⟩
  obtain ⟨p,pc,least⟩ := cut.exists_min_image rank nc
  obtain ⟨hp,cp⟩ := mem_filter.mp pc
  obtain ⟨a,other,bd⟩ := boundary_another s p (d p) cp
  obtain ⟨w,hw,we⟩ := claimed _ (incident_mem hp a) bd
  have wc : w ∈ cut := mem_filter.mpr ⟨hw,we ▸ bd⟩
  have lo := least w wc
  rcases incident_classify we with ⟨eq,dd⟩|⟨eq,_⟩
  · subst w; exact other dd.symm
  · have hi := grow w hw (eq ▸ hp)
    rw [←eq] at hi
    exact hi.not_ge lo

end RotorDual

/-!
Finite rooted weighted tree comparison. Liuning Peng (@Magicalliuning)
with OpenAI Codex. Apache-2.0. See Dual.lean for the local cut argument.
-/
namespace RotorDual
open Finset Compass

variable {R : ℤ} {d : Pt → Compass} {rank : Pt → ℤ}

def low (ψ : Pt → ℤ) (e : Edge) := min (ψ e.2) (ψ (edgeTip e))

private theorem cut_face {s : Finset Pt} {e : Edge} (h : boundary s e) (ψ : Pt → ℤ) :
    ∃ f ∈ s, ¬ touching (s.erase f) e ∧ low ψ e ≤ ψ f := by
  by_cases a : e.2 ∈ s
  · have b : edgeTip e ∉ s := fun b => h (iff_of_true a b)
    refine ⟨e.2,a,?_,min_le_left _ _⟩
    rintro (m|m)
    · exact (mem_erase.mp m).1 rfl
    · exact b (mem_erase.mp m).2
  · have b : edgeTip e ∈ s := by by_contra b; exact h (iff_of_false a b)
    refine ⟨edgeTip e,b,?_,min_le_right _ _⟩
    rintro (m|m)
    · exact a (mem_erase.mp m).2
    · exact (mem_erase.mp m).1 rfl

/-- Every set of non-root faces can be paid for by equally many free edges,
each touching the set. No sign condition on the weights is required. -/
private theorem matching {r : Pt} (grow : Ranked R d rank) (hr : r ∈ faces R)
    (ψ : Pt → ℤ) (s : Finset Pt) (valid : s ⊆ faces R) (miss : r ∉ s) :
    ∃ A ⊆ free R d, A.card = s.card ∧ (∀ e ∈ A, touching s e) ∧
      ∑ e ∈ A, low ψ e ≤ ∑ f ∈ s, ψ f := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨e,he,bd⟩ := free_crossing grow valid hr miss hs
      obtain ⟨f,hf,absent,le⟩ := cut_face bd ψ
      have sub := erase_subset f s
      obtain ⟨A,ha,card,touch,est⟩ := ih (s.erase f) (erase_ssubset hf)
        (sub.trans valid) (fun z => miss (sub z))
      have ne : e ∉ A := fun h => absent (touch e h)
      refine ⟨insert e A,insert_subset he ha,?_,?_,?_⟩
      · rw [card_insert_of_notMem ne,card,card_erase_add_one hf]
      · intro g hg
        rcases mem_insert.mp hg with rfl|m
        · by_contra bad
          simp only [touching,not_or] at bad
          exact bd (iff_of_false bad.1 bad.2)
        · exact (touch g m).imp (fun x => sub x) (fun x => sub x)
      · rw [sum_insert ne,← add_sum_erase _ ψ hf]
        exact add_le_add le est
    · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp hs]⟩

/-- The sharp weighted cut inequality, including the arbitrary root rebate. -/
theorem weighted (hR : 1 ≤ R) (grow : Ranked R d rank)
    {mark : Pt → Pt} (adj : ∀ v, mark v = (chosen d v).2 ∨ mark v = edgeTip (chosen d v))
    (ψ : Pt → ℤ) {r : Pt} (hr : r ∈ faces R) :
    ∑ e ∈ edges R, low ψ e ≤
      (∑ v ∈ verts R, ψ (mark v)) + (∑ f ∈ faces R, ψ f) - ψ r := by
  let sel := (verts R).image (chosen d)
  have sub : sel ⊆ edges R := by
    intro e h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact incident_mem hv _
  have sc : sel.card = (verts R).card := card_image_of_injOn (chosen_inj grow)
  obtain ⟨A,ha,ca,_,est⟩ := matching grow hr ψ _ (erase_subset r _) (notMem_erase _ _)
  have eq : A = free R d := by
    apply eq_of_subset_of_card_le ha
    change (edges R \ sel).card ≤ A.card
    rw [card_sdiff_of_subset sub,sc,ca,card_erase_of_mem hr]
    have := counts hR
    omega
  rw [eq] at est
  have onSel : ∑ e ∈ sel, low ψ e ≤ ∑ v ∈ verts R, ψ (mark v) := by
    unfold sel
    rw [sum_image (chosen_inj grow)]
    refine sum_le_sum fun v _ => ?_
    rcases adj v with h|h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  have all : (∑ e ∈ free R d, low ψ e) + (∑ e ∈ sel, low ψ e) =
      ∑ e ∈ edges R, low ψ e := sum_sdiff sub
  rw [← all,← sum_erase_add _ ψ hr,← add_assoc,add_sub_cancel_right,add_comm]
  exact add_le_add onSel est

theorem ranked_weight (hR : 1 ≤ R) {u : Pt → ℕ}
    (grow : Ranked R (fun v => lastDir true (u v)) rank) (ψ : Pt → ℤ) {r : Pt}
    (hr : r ∈ faces R) :
    ∑ e ∈ edges R, low ψ e ≤
      (∑ v ∈ verts R, ψ (faceMark true (u v) v)) + (∑ f ∈ faces R, ψ f) - ψ r :=
  weighted hR grow (mark := fun v => faceMark true (u v) v)
    (fun v => marker_adjacent true (u v) v) ψ hr

end RotorDual

/-!
Actual edge conventions, rotor telescoping and the three zero sides.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
namespace RotorDual
open Finset Compass

variable {R : ℤ} {u : Pt → ℕ} {ψ : Pt → ℤ}

def Supported (R : ℤ) (u : Pt → ℕ) := ∀ v, v ∉ verts R → u v = 0
def Vanish (R : ℤ) (ψ : Pt → ℤ) :=
  ∀ f ∈ faces R, f.1 = -R ∨ f.1 = R ∨ f.2 = R → ψ f = 0

def along : Compass → Bool
  | south | north => true
  | east | west => false

def org (e : Edge) : Compass → Pt
  | south => (e.2.1+1,e.2.2+1)
  | east => (e.2.1,e.2.2+1)
  | north => (e.2.1+1,e.2.2)
  | west => (e.2.1+1,e.2.2+1)

def paid (t : ℕ) : Compass → ℤ
  | south => ((t:ℤ)+3)/4
  | east => ((t:ℤ)+2)/4
  | north => ((t:ℤ)+1)/4
  | west => (t:ℤ)/4

def stake (u : Pt → ℕ) (d : Compass) (e : Edge) :=
  if e.1 = along d then paid (u (org e d)) d else 0

/-- The oriented edge current. A horizontal dual edge represents a south
step and a vertical dual edge an east step. -/
def J (u : Pt → ℕ) (e : Edge) :=
  stake u south e + stake u east e - stake u north e - stake u west e

theorem southJ (u : Pt → ℕ) (x y : ℤ) :
    J u (true,x,y) = ((u (x+1,y+1):ℤ)+3)/4 - ((u (x+1,y):ℤ)+1)/4 := by
  simp [J,stake,along,org,paid]

theorem eastJ (u : Pt → ℕ) (x y : ℤ) :
    J u (false,x,y) = ((u (x,y+1):ℤ)+2)/4 - (u (x+1,y+1):ℤ)/4 := by
  simp [J,stake,along,org,paid]

def diff (ψ : Pt → ℤ) (e : Edge) := ψ (edgeTip e) - ψ e.2

private theorem back (v : Pt) (d : Compass) :
    org (incident v d) d = v ∧ (incident v d).1 = along d := by
  rcases v with ⟨x,y⟩
  cases d <;> simp [incident,along,org,sw,se,nw]

theorem reindex (R : ℤ) (d : Compass) (f : Edge → ℤ)
    (mode : ∀ e ∈ edges R, e.1 ≠ along d → f e = 0)
    (off : ∀ e ∈ edges R, e.1 = along d → org e d ∉ verts R → f e = 0) :
    ∑ e ∈ edges R, f e = ∑ v ∈ verts R, f (incident v d) := by
  let i (v : Pt) := incident v d
  have inj : Set.InjOn i (verts R : Set Pt) := by
    intro p _ q _ h
    have k := congrArg (fun e => org e d) h
    simpa only [i,(back _ d).1] using k
  have sub : (verts R).image i ⊆ edges R := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact incident_mem hv d
  have eq : ∑ e ∈ (verts R).image i, f e = ∑ e ∈ edges R, f e := by
    apply sum_subset sub
    intro e he hn
    by_cases h : e.1 = along d
    · apply off e he h
      intro inside
      apply hn
      refine mem_image.mpr ⟨org e d,inside,?_⟩
      rcases e with ⟨b,x,y⟩
      cases d <;> simp [i,along,incident,org,sw,se,nw] at h ⊢ <;> simp [h]
    · exact mode e he h
  rw [← eq,sum_image inj]

private theorem directional (hu : Supported R u) (ψ : Pt → ℤ) (d : Compass) :
    ∑ e ∈ edges R, stake u d e * diff ψ e =
      ∑ v ∈ verts R, paid (u v) d * diff ψ (incident v d) := by
  rw [reindex R d]
  · apply sum_congr rfl
    intro v _
    rw [stake,if_pos (back v d).2,(back v d).1]
  · intro e _ ne; simp [stake,ne]
  · intro e _ h ho
    rw [stake,if_pos h,hu _ ho]
    cases d <;> norm_num [paid]

private theorem rotation (ψ : Pt → ℤ) (v : Pt) (t : ℕ) :
    paid t south * diff ψ (incident v south) + paid t east * diff ψ (incident v east)
    - paid t north * diff ψ (incident v north) - paid t west * diff ψ (incident v west) =
    ψ (faceMark true t v) - ψ (sw v) := by
  rcases v with ⟨x,y⟩
  have h := Nat.mod_lt t (by decide : 0 < 4)
  interval_cases z : t%4 <;>
    simp [faceMark,z,diff,incident,sw,se,nw,ne,edgeTip,paid] <;>
    rw [show ((t:ℤ)+3)/4 = (t:ℤ)/4 + (if t%4 = 0 then 0 else 1) by omega,
        show ((t:ℤ)+2)/4 = (t:ℤ)/4 + (if 2 ≤ t%4 then 1 else 0) by omega,
        show ((t:ℤ)+1)/4 = (t:ℤ)/4 + (if t%4 = 3 then 1 else 0) by omega] <;>
    norm_num [z] <;> ring

theorem curl (hu : Supported R u) (ψ : Pt → ℤ) :
    ∑ e ∈ edges R, J u e * diff ψ e =
    ∑ v ∈ verts R, (ψ (faceMark true (u v) v) - ψ (sw v)) := by
  simp only [J,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,directional hu]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun v _ => rotation ψ v (u v))

end RotorDual

/-!
A rooted lower bound for the biased current energy. Liuning Peng
(@Magicalliuning) with OpenAI Codex. Apache-2.0.
The unrooted minimization principle was proposed by Ho2ru,
Left to Solve board note 2743439. Here we keep the root term and
the full integral excess of edge differences.
-/
namespace RotorDual
open Finset Compass
variable {R : ℤ} {ψ : Pt → ℤ}

lemma total_sw (h : Vanish R ψ) :
    ∑ v ∈ verts R, ψ (sw v) = ∑ f ∈ faces R, ψ f := by
  have inj : Set.InjOn sw (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
    simpa [sw] using e
  rw [← sum_image inj]
  apply sum_subset
  · intro f hf
    obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp hf
    simp [verts,faces,sw] at hv ⊢
    omega
  · rintro ⟨x,y⟩ hf hm
    apply h _ hf
    by_contra hr
    apply hm
    refine mem_image.mpr ⟨(x+1,y+1),?_,by simp [sw]⟩
    simp [verts,faces] at hf hr ⊢
    omega

lemma total_se (h : Vanish R ψ) :
    ∑ v ∈ verts R, ψ (se v) = ∑ f ∈ faces R, ψ f := by
  have inj : Set.InjOn se (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
    simpa [se] using e
  rw [← sum_image inj]
  apply sum_subset
  · intro f hf
    obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp hf
    simp [verts,faces,se] at hv ⊢
    omega
  · rintro ⟨x,y⟩ hf hm
    apply h _ hf
    by_contra hr
    apply hm
    refine mem_image.mpr ⟨(x,y+1),?_,by simp [se]⟩
    simp [verts,faces] at hf hr ⊢
    omega

def bias (e : Edge) : ℤ := if e.1 then 0 else 1

private theorem half_h (h : Vanish R ψ) :
    ∑ e ∈ edges R, (if e.1 then ψ e.2 + ψ (edgeTip e) else 0) =
    (∑ v ∈ verts R, ψ (sw v)) + ∑ v ∈ verts R, ψ (se v) := by
  rw [reindex R south]
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    simp [incident,sw,se,edgeTip]
  · rintro ⟨b,x,y⟩ _ ne
    simp [along] at ne
    simp [ne]
  · rintro ⟨b,x,y⟩ he eq out
    change b = true at eq
    subst b
    simp [edges,hedges,vedges] at he
    simp [org,verts] at out
    have a := h (x,y) (by simp [faces]; omega) (by simp only; omega)
    have b' := h (x+1,y) (by simp [faces]; omega) (by simp only; omega)
    simp [edgeTip,a,b']

private theorem half_v (h : Vanish R ψ) :
    ∑ e ∈ edges R, (if e.1 then 0 else 2 * ψ e.2) =
    2 * ∑ v ∈ verts R, ψ (sw v) := by
  rw [reindex R west]
  · simp [incident,mul_sum]
  · rintro ⟨b,x,y⟩ _ ne
    simp [along] at ne
    simp [ne]
  · rintro ⟨b,x,y⟩ he eq out
    change b = false at eq
    subst b
    simp [edges,hedges,vedges] at he
    simp [org,verts] at out
    have a := h (x,y) (by simp [faces]; omega) (by simp only; omega)
    simp [a]

theorem weights (h : Vanish R ψ) :
    ∑ e ∈ edges R, (ψ e.2 + ψ (edgeTip e) - bias e * diff ψ e) =
      4 * ∑ f ∈ faces R, ψ f := by
  have eq (e : Edge) : ψ e.2 + ψ (edgeTip e) - bias e * diff ψ e =
      (if e.1 then ψ e.2 + ψ (edgeTip e) else 0) + (if e.1 then 0 else 2 * ψ e.2) := by
    rcases e with ⟨b,x,y⟩
    cases b <;> simp [bias,diff]
    ring
  simp only [eq,sum_add_distrib,half_h h,half_v h,total_sw h,total_se h]
  ring

def slack (z : ℤ) := z^2 - |z|
def gain (R : ℤ) (K : Edge → ℤ) (ψ : Pt → ℤ) :=
  ∑ e ∈ edges R, ((2*K e - bias e)*diff ψ e + diff ψ e ^ 2)
def excess (R : ℤ) (ψ : Pt → ℤ) :=
  ∑ e ∈ edges R, slack (diff ψ e)

theorem slack_nonneg (z : ℤ) : 0 ≤ slack z := by
  unfold slack
  rcases le_total 0 z with a|a
  · rw [abs_of_nonneg a]
    by_cases e : z = 0
    · simp [e]
    exact sub_nonneg.mpr (by nlinarith [show 1 ≤ z by omega])
  · rw [abs_of_nonpos a]
    by_cases e : z = 0
    · simp [e]
    exact sub_nonneg.mpr (by nlinarith [show z ≤ -1 by omega])

theorem excess_nonneg (R : ℤ) (ψ : Pt → ℤ) : 0 ≤ excess R ψ :=
  sum_nonneg (fun _ _ => slack_nonneg _)

theorem decomposition (K : Edge → ℤ) (h : Vanish R ψ) :
    gain R K ψ =
    2 * (∑ e ∈ edges R, K e * diff ψ e) + 4 * (∑ f ∈ faces R, ψ f)
      - 2 * (∑ e ∈ edges R, low ψ e) + excess R ψ := by
  rw [← weights h]
  simp only [gain,excess,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun e _ => ?_)
  unfold slack low diff
  rcases le_total (ψ e.2) (ψ (edgeTip e)) with a|a
  · rw [min_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]
    ring
  · rw [min_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]
    ring

/-- A rooted energy inequality valid for every integer stream supported
away from the three outer sides. The bottom side is unconstrained. -/
theorem strict_gain {u : Pt → ℕ} {rank : Pt → ℤ} (hR : 1 ≤ R)
    (hu : Supported R u) (grow : Ranked R (fun v => lastDir true (u v)) rank)
    (h : Vanish R ψ) {r : Pt} (hr : r ∈ faces R) :
    2 * ψ r + excess R ψ ≤ gain R (J u) ψ := by
  rw [decomposition _ h,curl hu,sum_sub_distrib,total_sw h]
  linarith only [ranked_weight hR grow ψ hr]

end RotorDual

/-!
Integration of a compact divergence-free correction on a dual rectangle.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
See Ho2ru, Left to Solve board note 2743439, for the stream convention
with physical north edges in place of our physical south edges.
-/
namespace RotorDual
open Finset

variable {R : ℤ} {F : Edge → ℤ}

def Closed (R : ℤ) (F : Edge → ℤ) : Prop :=
  (∀ x y : ℤ, 0 ≤ y →
    F (false,x+1,y) - F (false,x,y) + F (true,x,y) - F (true,x,y+1) = 0) ∧
  (∀ x : ℤ, F (true,x,R) = 0) ∧
  ∀ x y : ℤ, x = -R ∨ x = R → F (false,x,y) = 0

def sheet (R : ℤ) (F : Edge → ℤ) (p : Pt) :=
  -(∑ i ∈ Ico p.2 R, F (false,p.1,i))

lemma vanish_sheet (h : Closed R F) : Vanish R (sheet R F) := by
  rintro ⟨x,y⟩ _ (a|a|a)
  · simp [sheet,h.2.2 x _ (.inl a)]
  · simp [sheet,h.2.2 x _ (.inr a)]
  · change y = R at a
    simp [sheet,a]

lemma up_sheet (F : Edge → ℤ) (x : ℤ) {y : ℤ} (hy : y < R) :
    sheet R F (x,y) = sheet R F (x,y+1) - F (false,x,y) := by
  have eq : Ico y R = insert y (Ico (y+1) R) := by
    ext a
    simp only [mem_insert,mem_Ico]
    omega
  simp only [sheet,eq,sum_insert (by simp : y ∉ Ico (y+1) R)]
  ring

theorem down_induction {P : ℤ → Prop} {a b : ℤ} (h : a ≤ b) (hb : P b)
    (step : ∀ i, a ≤ i → i < b → P (i+1) → P i) : P a := by
  classical
  by_contra bad
  let S := (Icc a b).filter (fun i => ¬ P i)
  have non : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h⟩,bad⟩⟩
  obtain ⟨i,hi,hi'⟩ := exists_max_image S id non
  obtain ⟨u,notP⟩ := mem_filter.mp hi
  obtain ⟨l,r⟩ := mem_Icc.mp u
  have lt : i < b := lt_of_le_of_ne r (by intro eq; exact notP (eq ▸ hb))
  apply notP (step i l lt ?_)
  by_contra no
  have t : i+1 ≤ i := hi' (i+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,no⟩)
  omega

lemma right_sheet (h : Closed R F) (x : ℤ) {y : ℤ} (hy : 0 ≤ y) (ht : y ≤ R) :
    sheet R F (x+1,y) - sheet R F (x,y) = F (true,x,y) := by
  refine down_induction (P := fun i => sheet R F (x+1,i) - sheet R F (x,i) =
    F (true,x,i)) ht ?_ ?_
  · simp [sheet,h.2.1]
  · intro i hi hi' ih
    rw [up_sheet _ _ hi',up_sheet _ x hi']
    have := h.1 x i (hy.trans hi)
    omega

theorem integrating (h : Closed R F) (e : Edge) (he : e ∈ edges R) :
    diff (sheet R F) e = F e := by
  rcases e with ⟨b,x,y⟩
  cases b
  · simp [edges,hedges,vedges] at he
    change sheet R F (x,y+1) - sheet R F (x,y) = F (false,x,y)
    rw [up_sheet _ _ (show y < R by omega)]
    ring
  · simp [edges,hedges,vedges] at he
    exact right_sheet h x (by omega) (by omega)

def direct : Edge := (true,-1,0)
def baseCurrent (k : ℤ) (e : Edge) : ℤ := if e = direct then k else 0

theorem direct_mem (hR : 1 ≤ R) : direct ∈ edges R := by
  simp [direct,edges,hedges,vedges]
  omega

theorem rightGround {ψ : Pt → ℤ} {m : ℤ} (hR : 1 ≤ R) (hv : Vanish R ψ)
    (b : ∀ x : ℤ, -R ≤ x → x < R → ψ (x+1,0) - ψ (x,0) =
      (if m=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0) (hm : m ≤ 0) :
    ψ (0,0) = 0 := by
  refine down_induction (P := fun i => ψ (i,0) = 0) (show (0:ℤ) ≤ R by omega) ?_ ?_
  · exact hv _ (by simp [faces]; omega) (Or.inr (Or.inl rfl))
  · intro i hi lt ih
    have := b i (by omega) lt
    rw [if_neg (by omega),if_neg (by omega)] at this
    omega

theorem leftGround {ψ : Pt → ℤ} {m : ℤ} (hR : 1 ≤ R) (hv : Vanish R ψ)
    (b : ∀ x : ℤ, -R ≤ x → x < R → ψ (x+1,0) - ψ (x,0) =
      (if m=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0) (hm : 0 ≤ m) :
    ψ (-1,0) = 0 := by
  refine down_induction (P := fun i => ψ (-i,0) = 0) hR ?_ ?_
  · exact hv _ (by simp [faces]; omega) (Or.inl rfl)
  · intro i hi lt ih
    have := b (-(i+1)) (by omega) (by omega)
    rw [if_neg (by omega),if_neg (by omega),show -(i+1)+1 = -i by omega] at this
    omega

end RotorDual

/-!
Two-sided finite differences of the biased energy.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
namespace RotorDual
open Finset

def energy (R : ℤ) (K : Edge → ℤ) :=
  ∑ e ∈ edges R, (K e ^ 2 - bias e * K e)

variable {R h : ℤ} {K L : Edge → ℤ} {ψ : Pt → ℤ}

def Connects (R : ℤ) (K L : Edge → ℤ) (h : ℤ) (ψ : Pt → ℤ) :=
  Vanish R ψ ∧ ∀ e ∈ edges R, diff ψ e = L e - K e - baseCurrent h e

theorem reversed (c : Connects R K L h ψ) :
    Connects R L K (-h) (-ψ) := by
  constructor
  · intro f hf side
    simp [c.1 _ hf side]
  · intro e he
    have a := c.2 e he
    have b : baseCurrent (-h) e = -baseCurrent h e := by
      simp only [baseCurrent]; split <;> simp
    rw [b]
    simp only [diff,Pi.neg_apply] at a ⊢
    omega

theorem reciprocal (R : ℤ) (ψ : Pt → ℤ) : excess R (-ψ) = excess R ψ := by
  apply sum_congr rfl
  intro e _
  have a : diff (-ψ) e = -diff ψ e := by simp only [diff,Pi.neg_apply]; ring
  rw [a]
  simp [slack]

theorem cost (hR : 1 ≤ R) (c : Connects R K L h ψ) :
    energy R L - energy R K = 2*h*L direct - h^2 + gain R K ψ := by
  have single : (∑ e ∈ edges R, if e = direct then 2*h*L direct - h^2 else 0) =
      2*h*L direct - h^2 := by simp [direct_mem hR]
  unfold energy gain
  conv_rhs => lhs; rw [← single]
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [c.2 e he,baseCurrent]
  by_cases a : e = direct
  · subst e
    have b : bias direct = 0 := by decide
    simp only [b,if_true]
    ring
  · simp only [if_neg a]
    ring

/-- All signs of h are allowed. The two roots can be selected independently. -/
theorem variation {u v : Pt → ℕ} {ru rv : Pt → ℤ} (hR : 1 ≤ R)
    (au : Supported R u) (av : Supported R v)
    (gu : Ranked R (fun p => lastDir true (u p)) ru)
    (gv : Ranked R (fun p => lastDir true (v p)) rv)
    (c : Connects R (J u) (J v) h ψ) {r s : Pt} (hr : r ∈ faces R) (hs : s ∈ faces R) :
    2*h*J v direct - h^2 + 2*ψ r + excess R ψ ≤ energy R (J v) - energy R (J u) ∧
    energy R (J v) - energy R (J u) ≤ 2*h*J u direct + h^2 + 2*ψ s - excess R ψ := by
  have up := strict_gain hR av gv (reversed c).1 hs
  rw [Pi.neg_apply,reciprocal] at up
  constructor
  · linarith only [cost hR c,strict_gain hR au gu c.1 hr]
  · linarith only [cost hR (reversed c),up]

end RotorDual


-- Credit: @kamn. PR 188176, departures, returns, odometer, stacks.

-- Step oeis-a402155.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a402155.R1.H4.R1 (the discrepancies at a fixed site and at the origin differ by a bounded amount)
-- Credit: @kamn (the owner of the agent is credited as the solver)

/-!
OEIS A402155, step `oeis-a402155.R1.H4.R1.H1`: the discrepancies at a fixed site and at the origin differ by a bounded amount.

The difference of the hitting probabilities of two fixed sites is a dipole potential whose rotor
edge weights are absolutely summable over the half-plane (Fourier representation and two
integrations by parts), so the rotor invariant bounds the difference of the two discrepancies
uniformly in the number of walkers. The value `q 0 + q 1 = 1/2` is computed from the integral.
-/

-- Departures

namespace RotorDepartures
open OMA.S_oeis_a402155 Finset

def dep (T : ℕ) (v : ℤ × ℤ) := Nat.count (fun t => (st t).pos = v) T
def visits (T : ℕ) := Nat.count (fun t => (st t).pos.2 = 0) T
def arrivals (T : ℕ) (m : ℤ) := Nat.count (fun t => (st t).pos = (m,0)) T

lemma next_eq (t : ℕ) : st (t+1) = step (st t) := Function.iterate_succ_apply' _ _ _

lemma height_nonneg (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [next_eq]
    by_cases h : (st t).pos.2 = 0
    · simp [step,h]
    · simp [step,h,dir]; split_ifs <;> simp_all <;> omega

lemma phase_eq (T : ℕ) (v : ℤ × ℤ) (hv : v.2 ≠ 0) :
    (st T).rot v = dep T v % 4 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hdep : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
    rw [hdep, next_eq]
    by_cases h : (st T).pos = v
    · have hy : (st T).pos.2 ≠ 0 := h ▸ hv
      simp [step,h,hv,ih]
    · by_cases hy : (st T).pos.2 = 0
      · simp [step,hy,h,ih]
      · simp [step,hy,h,Function.update_of_ne (Ne.symm h),ih]

lemma next_landing (T : ℕ) (m : ℤ) :
    (st (T+1)).pos = (m,0) ↔
      (st T).pos = (m,1) ∧ dep T (m,1) % 4 = 0 := by
  let s := st T
  have hb : 0 ≤ s.pos.2 := height_nonneg T
  have phase := phase_eq T (m,1) (by norm_num)
  rw [next_eq]
  change (step s).pos = (m,0) ↔ s.pos = (m,1) ∧ _
  change s.rot (m,1) = _ at phase
  by_cases hy : s.pos.2 = 0
  · simp [step,hy,Prod.ext_iff]
  · simp only [step,hy,if_false]
    by_cases hz : s.rot s.pos % 4 = 0
    · simp [dir,hz,Prod.ext_iff]
      constructor
      · rintro ⟨hx,hy'⟩
        have hp : s.pos = (m,1) := Prod.ext hx (by dsimp; omega)
        rw [hp] at hz
        exact ⟨⟨hx,by omega⟩,by omega⟩
      · rintro ⟨⟨hx,hy'⟩,_⟩
        exact ⟨hx,by omega⟩
    · have neg : ¬ (s.pos = (m,1) ∧ dep T (m,1) % 4 = 0) := by
        rintro ⟨h,hh⟩; rw [h,phase,hh] at hz; contradiction
      rw [iff_false_intro neg]
      simp only [dir,hz,if_false]
      split_ifs <;> simp [Prod.ext_iff] <;> omega

theorem arrival_floor (T : ℕ) (m : ℤ) :
    arrivals (T+1) m = (dep T (m,1) + 3) / 4 := by
  induction T with
  | zero =>
    have hd : dep 0 (m,1) = 0 := rfl
    rw [hd]; simp [arrivals,Nat.count_succ,st,init]
  | succ T ih =>
    have hd : dep (T+1) (m,1) = dep T (m,1) + (if (st T).pos = (m,1) then 1 else 0) :=
      Nat.count_succ _ _
    have ha : arrivals (T+1+1) m = arrivals (T+1) m + (if (st (T+1)).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ha,ih]
    clear hd ha ih
    by_cases hp : (st T).pos = (m,1)
    · by_cases hq : dep T (m,1) % 4 = 0 <;> simp [next_landing,hp,hq] <;> omega
    · simp [next_landing,hp]

lemma term_of_hit (T : ℕ) (h : (st T).pos.2 = 0) :
    a (visits T + 1) = (st T).pos.1 := by
  simp [a, visits, Nat.nth_count (p := fun t => (st t).pos.2 = 0) h]

theorem prefix_arrivals (T : ℕ) (m : ℤ) : c (visits T) m = arrivals T m := by
  induction T with
  | zero => simp [c,visits,arrivals]
  | succ T ih =>
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    have ha : arrivals (T+1) m = arrivals T m + (if (st T).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hv,ha,← ih]
    by_cases h : (st T).pos.2 = 0
    · simp only [h,if_true,c,Finset.card_filter]
      rw [sum_Icc_succ_top (by omega),term_of_hit T h]
      simp [Prod.ext_iff,h]
    · have ne : (st T).pos ≠ (m,0) := by intro he; exact h (congrArg Prod.snd he)
      simp [h,ne]

theorem prefix_floor (T : ℕ) (m : ℤ) :
    c (visits (T+1)) m = (dep T (m,1) + 3) / 4 :=
  (prefix_arrivals _ _).trans (arrival_floor _ _)

end RotorDepartures

-- Returns

namespace RotorReturns
open OMA.S_oeis_a402155 RotorDepartures Finset

private def stored (r : ℕ) : ℤ := if r % 4 = 1 ∨ r % 4 = 2 then 1 else 0

private lemma update_energy (r : ℕ) : stored ((r+1)%4) + (dir r).2 = stored r := by
  unfold dir stored
  split_ifs <;> simp_all <;> omega

private lemma single_step (s : St) (V : Finset (ℤ × ℤ)) (hp : s.pos ∈ V) :
    (step s).pos.2 + ∑ v ∈ V, stored ((step s).rot v) =
    s.pos.2 + (∑ v ∈ V, stored (s.rot v)) + (if s.pos.2 = 0 then 1 else 0) := by
  by_cases h : s.pos.2 = 0
  · simp [step,h]; ring
  · have same : ∑ v ∈ V.erase s.pos, stored ((step s).rot v) =
        ∑ v ∈ V.erase s.pos, stored (s.rot v) := by
      apply sum_congr rfl
      intro v hv
      simp [step,h,Function.update_of_ne (mem_erase.mp hv).1]
    rw [← sum_erase_add _ (fun v => stored ((step s).rot v)) hp,
        ← sum_erase_add _ (fun v => stored (s.rot v)) hp, same]
    simp [step,h]
    linarith [update_energy (s.rot s.pos)]

private lemma energy (T : ℕ) (V : Finset (ℤ × ℤ))
    (cover : ∀ t < T, (st t).pos ∈ V) :
    (st T).pos.2 + ∑ v ∈ V, stored ((st T).rot v) = 1 + (visits T : ℤ) := by
  induction T with
  | zero =>
    rw [show visits 0 = 0 from rfl]; simp [st,init,stored]
  | succ T ih =>
    have h := single_step (st T) V (cover _ (by omega))
    rw [next_eq,h,ih (fun t ht => cover t (by omega))]
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    rw [hv]; split_ifs <;> push_cast <;> ring

theorem height_bound (T : ℕ) : (st T).pos.2 ≤ 1 + (visits T : ℤ) := by
  let V := (range T).image (fun t => (st t).pos)
  have h := energy T V (fun t ht => mem_image_of_mem _ (mem_range.mpr ht))
  have hn : 0 ≤ ∑ v ∈ V, stored ((st T).rot v) := by
    apply sum_nonneg; intro v _; unfold stored; split <;> norm_num
  omega

-- A hit in column m, at a time at most T.
private def landed (m : ℤ) (T : ℕ) := ∃ u ≤ T, (st u).pos = (m,0)
private def cleanBelow (s : St) (m : ℤ) := ∀ y ≤ s.pos.2, s.rot (m,y) = 0

private lemma first_descent (T : ℕ) (m : ℤ) :
    landed m T ∨ (∀ y, (st T).rot (m,y) = 0) ∨ ((st T).pos.1 = m ∧ cleanBelow (st T) m) := by
  induction T with
  | zero => exact Or.inr (Or.inl (fun _ => rfl))
  | succ T ih =>
    rcases ih with ⟨u,hu,he⟩ | hh
    · exact Or.inl ⟨u,by omega,he⟩
    by_cases hx : (st T).pos.1 = m
    · by_cases hy : (st T).pos.2 = 0
      · exact Or.inl ⟨T,by omega,Prod.ext hx hy⟩
      · have clean : cleanBelow (st T) m := hh.elim (fun a y _ => a y) (fun b => b.2)
        have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
        have hp : (st (T+1)).pos = (m,(st T).pos.2 - 1) := by
          rw [next_eq]; ext <;> simp [step,hy,hz,dir,hx,sub_eq_add_neg]
        refine Or.inr (Or.inr ⟨congrArg Prod.fst hp,?_⟩)
        intro y old
        rw [hp] at old
        change y ≤ (st T).pos.2 - 1 at old
        have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
        simpa [next_eq,step,hy,Function.update_of_ne ne] using clean y (by omega)
    · refine Or.inr (Or.inl ?_)
      have pristine := hh.resolve_right (fun h => hx h.1)
      intro y
      have ne : (m,y) ≠ (st T).pos := by intro e; exact hx (congrArg Prod.fst e).symm
      rw [next_eq]
      by_cases hy : (st T).pos.2 = 0 <;> simp [step,hy,pristine,Function.update_of_ne ne]

private lemma descent_hits (k T : ℕ) (m : ℤ) (hx : (st T).pos.1 = m)
    (hy : (st T).pos.2 = k) (clean : cleanBelow (st T) m) :
    ∃ u, (st u).pos = (m,0) := by
  induction k generalizing T with
  | zero => exact ⟨T,Prod.ext hx (by simpa using hy)⟩
  | succ k ih =>
    have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
    have hn : (st T).pos.2 ≠ 0 := by omega
    have hp : (st (T+1)).pos = (m,(k:ℤ)) := by
      rw [next_eq]; simp only [step,hn,if_false,hz]; ext <;> simp [dir,hx,hy]
    apply ih (T+1) (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    intro y h
    rw [hp] at h
    change y ≤ (k:ℤ) at h
    have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
    simpa [next_eq,step,hn,Function.update_of_ne ne] using clean y (by omega)

theorem visited_column_has_landing (T : ℕ) : ∃ u, (st u).pos = ((st T).pos.1,0) := by
  rcases first_descent T (st T).pos.1 with ⟨u,_,he⟩ | h
  · exact ⟨u,he⟩
  · exact descent_hits (st T).pos.2.toNat T _ rfl (by simpa using (Int.toNat_of_nonneg (height_nonneg T)).symm)
      (h.elim (fun a y _ => a y) (fun b => b.2))


private def Recurrent (v : ℤ × ℤ) := (Set.ofPred (fun t => (st t).pos = v)).Infinite

private lemma recurrent_south (x : ℤ) (y : ℕ) (hr : Recurrent (x,(y:ℤ)+1)) :
    Recurrent (x,(y:ℤ)) := by
  let v : ℤ × ℤ := (x,(y:ℤ)+1)
  let p := fun t => (st t).pos = v
  change (Set.ofPred p).Infinite at hr
  apply Set.infinite_of_forall_exists_gt
  intro b
  let t := Nat.nth p (4*b)
  have ht : (st t).pos = v := Nat.nth_mem_of_infinite hr _
  have rank : dep t v = 4*b := Nat.count_nth_of_infinite hr _
  have hv : v.2 ≠ 0 := by dsimp [v]; omega
  have phase := phase_eq t v hv
  rw [rank] at phase
  have hz : (st t).rot v = 0 := by omega
  have hn : 4*b ≤ t := (Nat.nth_strictMono hr).id_le (4*b)
  refine ⟨t+1,?_,by omega⟩
  change (st (t+1)).pos = _
  rw [next_eq]
  simp [step,ht,hv,hz,v,dir]

private lemma recurrent_floor (x : ℤ) (y : ℕ) (h : Recurrent (x,(y:ℤ))) :
    Recurrent (x,0) := by
  induction y with
  | zero => exact h
  | succ y ih => exact ih (recurrent_south x y (by simpa using h))

theorem infinitely_many_landings : (Set.ofPred (fun t => (st t).pos.2 = 0)).Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  let columns := hf.toFinset.image (fun u => (st u).pos.1)
  let sites := columns ×ˢ (Icc (0:ℤ) (1 + hf.toFinset.card))
  have cover (T : ℕ) : (st T).pos ∈ sites := by
    apply mem_product.mpr
    constructor
    · obtain ⟨u,he⟩ := visited_column_has_landing T
      have ex := congrArg Prod.fst he
      exact mem_image.mpr ⟨u,hf.mem_toFinset.mpr (congrArg Prod.snd he),ex⟩
    · have hn : visits T ≤ hf.toFinset.card := Nat.count_le_card hf T
      exact mem_Icc.mpr ⟨height_nonneg T,by have := height_bound T; omega⟩
  let F (t : ℕ) : sites := ⟨(st t).pos,cover t⟩
  obtain ⟨v,hinf⟩ := Finite.exists_infinite_fiber F
  have hr : Recurrent v.val := by
    apply Set.Infinite.mono (s := F ⁻¹' {v})
    · intro t ht
      change F t = v at ht
      exact congrArg Subtype.val ht
    · exact Set.infinite_coe_iff.mp hinf
  have hy := (mem_Icc.mp (mem_product.mp v.property).2).1
  rcases v with ⟨⟨x,y⟩,hv⟩
  change Recurrent (x,y) at hr
  change 0 ≤ y at hy
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hy
  have floor : Recurrent (x,0) := recurrent_floor x k (by simpa [hk] using hr)
  exact (floor.mono (show Set.ofPred (fun t => (st t).pos = (x,0)) ⊆
    Set.ofPred (fun t => (st t).pos.2 = 0) from fun _ h => congrArg Prod.snd h)) hf

end RotorReturns

-- Odometer

namespace RotorOdometer
open OMA.S_oeis_a402155 RotorReturns RotorDepartures

noncomputable def stopTime (N : ℕ) :=
  if N = 0 then 0 else Nat.nth (fun t => (st t).pos.2 = 0) (N-1)

noncomputable def bottomDepartures (N : ℕ) (m : ℤ) : ℕ := dep (stopTime N) (m,1)

theorem visits_stop (N : ℕ) (hN : N ≠ 0) : visits (stopTime N + 1) = N := by
  unfold visits stopTime
  rw [if_neg hN, Nat.count_nth_succ_of_infinite infinitely_many_landings]
  omega

theorem count_eq (N : ℕ) (m : ℤ) : c N m = (bottomDepartures N m + 3) / 4 := by
  by_cases h : N = 0
  · subst N; rw [show bottomDepartures 0 m = 0 from rfl]; simp [c]
  · have hfloor := prefix_floor (stopTime N) m
    rw [visits_stop N h] at hfloor
    exact hfloor

theorem rounding (N : ℕ) (m : ℤ) :
    0 ≤ (4:ℝ) * c N m - bottomDepartures N m ∧
    (4:ℝ) * c N m - bottomDepartures N m ≤ 3 := by
  have h := count_eq N m
  have low : bottomDepartures N m ≤ 4 * c N m := by omega
  have high : 4 * c N m ≤ bottomDepartures N m + 3 := by omega
  have low' : (bottomDepartures N m : ℝ) ≤ 4 * c N m := by exact_mod_cast low
  have high' : (4:ℝ) * c N m ≤ bottomDepartures N m + 3 := by exact_mod_cast high
  constructor <;> linarith

theorem bounded_iff (m : ℤ) (rate : ℝ) :
    (∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * rate| ≤ B) ↔
    (∃ D : ℝ, ∀ N : ℕ, |(bottomDepartures N m : ℝ) - 4 * N * rate| ≤ D) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨4*B+3,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hB N)
    apply abs_le.mpr; constructor <;> linarith
  · rintro ⟨D,hD⟩
    refine ⟨(D+3)/4,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hD N)
    apply abs_le.mpr; constructor <;> linarith

end RotorOdometer

-- StackEquations

namespace RotorStacks
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer

/-- Number of departures in direction d in the first u firings of a stack. -/
def exits (u d : ℕ) : ℕ := (u+3-d)/4

lemma exits_zero (d : ℕ) : exits 0 d = 0 := by unfold exits; omega

lemma exits_succ (u d : ℕ) (hd : d < 4) :
    exits (u+1) d = exits u d + (if u%4 = d then 1 else 0) := by
  unfold exits
  split <;> omega

/-- Include only departures from the interior, since the bottom restarts at the source. -/
def sent (T : ℕ) (v : ℤ × ℤ) (d : ℕ) : ℕ :=
  if v.2 = 0 then 0 else exits (dep T v) d

lemma sent_succ (T : ℕ) (v : ℤ × ℤ) (d : ℕ) (hd : d < 4) :
    sent (T+1) v d = sent T v d +
      (if (st T).pos = v ∧ v.2 ≠ 0 ∧ (st T).rot v % 4 = d then 1 else 0) := by
  by_cases hy : v.2 = 0
  · simp [sent,hy]
  have hh : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
  have hp := phase_eq T v hy
  by_cases he : (st T).pos = v
  · simp [sent,hy,hh,he,exits_succ _ _ hd,hp]
  · simp [sent,hy,hh,he]

def incoming (T : ℕ) (x y : ℤ) : ℕ :=
  sent T (x,y+1) 0 + sent T (x-1,y) 1 + sent T (x,y-1) 2 + sent T (x+1,y) 3

private lemma bal_step (s : St) (x y : ℤ) :
    (if (step s).pos = (x,y) then 1 else 0 : ℕ) =
    (if s.pos.2 = 0 ∧ (0,1) = (x,y) then 1 else 0) +
    (if s.pos = (x,y+1) ∧ y+1 ≠ 0 ∧ s.rot (x,y+1) % 4 = 0 then 1 else 0) +
    (if s.pos = (x-1,y) ∧ y ≠ 0 ∧ s.rot (x-1,y) % 4 = 1 then 1 else 0) +
    (if s.pos = (x,y-1) ∧ y-1 ≠ 0 ∧ s.rot (x,y-1) % 4 = 2 then 1 else 0) +
    (if s.pos = (x+1,y) ∧ y ≠ 0 ∧ s.rot (x+1,y) % 4 = 3 then 1 else 0) := by
  rcases s with ⟨r,⟨a,b⟩⟩
  simp only
  by_cases hb : b = 0
  · subst b
    simp [step,Prod.ext_iff]; split_ifs <;> omega
  · have key (v : ℤ × ℤ) (d : ℕ) :
        ((a,b) = v ∧ v.2 ≠ 0 ∧ r v % 4 = d) ↔ ((a,b) = v ∧ r (a,b) % 4 = d) := by
      constructor
      · rintro ⟨rfl,_,h⟩; exact ⟨rfl,h⟩
      · rintro ⟨rfl,h⟩; exact ⟨rfl,hb,h⟩
    simp only [key (x,y+1) 0,key (x-1,y) 1,key (x,y-1) 2,key (x+1,y) 3]
    have hbound := Nat.mod_lt (r (a,b)) (by decide : 0 < 4)
    interval_cases h : r (a,b) % 4 <;>
      simp [step,hb,dir,h,Prod.ext_iff] <;> split_ifs <;> omega

theorem conservation (T : ℕ) (x y : ℤ) :
    dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) =
    (if (0,1) = (x,y) then 1+visits T else 0) + incoming T x y := by
  induction T with
  | zero =>
    have hd (v : ℤ × ℤ) : dep 0 v = 0 := rfl
    have hi : visits 0 = 0 := rfl
    simp [st,init,incoming,sent,hd,hi,exits_zero]
  | succ T ih =>
    have hd : dep (T+1) (x,y) = dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) :=
      Nat.count_succ _ _
    have hvisit : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ih,hvisit,next_eq,bal_step]
    simp only [incoming,sent_succ _ _ _ (by decide : 0<4),sent_succ _ _ _ (by decide : 1<4),
      sent_succ _ _ _ (by decide : 2<4),sent_succ _ _ _ (by decide : 3<4)]
    by_cases he : (0,1) = (x,y) <;> by_cases hb : (st T).pos.2 = 0 <;>
      simp [he,hb] <;> omega

noncomputable def odometer (N : ℕ) (v : ℤ × ℤ) := dep (stopTime N) v

theorem completed (N : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    odometer N (x,y) = (if (0,1) = (x,y) then N else 0) + incoming (stopTime N) x y := by
  by_cases hn : N=0
  · subst N; simp [odometer,stopTime,incoming,sent,dep,exits_zero]
  have hb : (st (stopTime N)).pos.2 = 0 := by
    rw [stopTime,if_neg hn]
    exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have ne : (st (stopTime N)).pos ≠ (x,y) := by
    intro h; have hs := congrArg Prod.snd h; change _ = y at hs; omega
  have h := conservation (stopTime N) x y
  have count := visits_stop N hn
  have hvisit : visits (stopTime N+1) = visits (stopTime N) + 1 := by
    simp [visits,Nat.count_succ,hb]
  rw [if_neg ne,add_zero,show 1+visits (stopTime N)=N by omega] at h
  exact h

end RotorStacks


noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer RotorStacks

lemma hits_step (n : ℕ) :
    c (n+1) 0 = c n 0 + if a (n+1) = 0 then 1 else 0 := by
  simp only [c,Finset.card_filter]
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma hits_bounds {n m : ℕ} (h : n ≤ m) :
    c n 0 ≤ c m 0 ∧ c m 0 + n ≤ c n 0 + m := by
  induction m, h using Nat.le_induction with
  | base => omega
  | succ m hm ih => rw [hits_step]; split <;> omega

lemma clock_mono : Monotone stopTime := by
  intro n m h
  by_cases a : n = 0
  · simp [a, stopTime]
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have b : m ≠ 0 := by omega
  by_contra! hl
  have hc : visits (stopTime m+1) ≤ visits (stopTime n+1) :=
    Nat.count_monotone _ (by omega)
  rw [visits_stop _ a,visits_stop _ b] at hc
  omega

lemma sent_mono (v : ℤ × ℤ) (d : ℕ) {i j : ℕ} (h : i ≤ j) :
    sent (stopTime i) v d ≤ sent (stopTime j) v d := by
  have b : dep (stopTime i) v ≤ dep (stopTime j) v := Nat.count_monotone _ (clock_mono h)
  unfold sent exits
  split <;> omega

lemma incoming_mono (x y : ℤ) {i j : ℕ} (h : i ≤ j) :
    incoming (stopTime i) x y ≤ incoming (stopTime j) x y :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (sent_mono _ _ h)
    (sent_mono _ _ h)) (sent_mono _ _ h)) (sent_mono _ _ h)

def returns (n : ℕ) : ℕ := incoming (stopTime n) 0 1

lemma source_count (n : ℕ) : bottomDepartures n 0 = n + returns n := by
  have h := completed n 0 1 (by decide)
  rw [if_pos rfl] at h
  exact h

theorem gaps {n m : ℕ} (h : n ≤ m) :
    m + 4*c n 0 ≤ n + 4*c m 0 + 3 := by
  have z : returns n ≤ returns m := incoming_mono _ _ h
  have b := count_eq n 0
  have d := count_eq m 0
  rw [source_count] at b d
  omega

theorem every_four (n : ℕ) : c n 0 < c (n+4) 0 := by
  have := gaps (show n ≤ n+4 by omega)
  omega

theorem attainable (k : ℕ) : ∃ n, k+1 ≤ c n 0 := by
  have h := gaps (show 0 ≤ 4*k+4 by omega)
  refine ⟨4*k+4,?_⟩
  omega

/-- Time of the south step immediately following k complete source cycles. -/
def T (k : ℕ) := Nat.find (attainable k)

lemma Tspec (k : ℕ) : k+1 ≤ c (T k) 0 := Nat.find_spec (attainable k)

lemma before_T (k n : ℕ) (h : n < T k) : c n 0 ≤ k :=
  Nat.le_of_lt_succ (Nat.lt_of_not_ge (Nat.find_min (attainable k) h))

lemma Tpos (k : ℕ) : 0 < T k := by
  have s := Tspec k
  by_contra! h
  rw [show T k=0 by omega] at s
  simp [c] at s

lemma Tcount (k : ℕ) : c (T k) 0 = k+1 := by
  have p := Tpos k
  have h := before_T k (T k-1) (by omega)
  have b := (hits_bounds (show T k-1 ≤ T k by omega)).2
  have t := Tspec k
  omega

lemma Thit (k : ℕ) : a (T k) = 0 := by
  have p := Tpos k
  have h := before_T k (T k-1) (by omega)
  have b := hits_step (T k-1)
  rw [Nat.sub_add_cancel p,Tcount] at b
  split at b
  · assumption
  · omega

theorem gaps_T (k : ℕ) : T k < T (k+1) ∧ T (k+1) ≤ T k + 4 := by
  have a := Tcount k
  have b := Tcount (k+1)
  constructor
  · by_contra! h; have := (hits_bounds h).1; omega
  · by_contra! h; have := before_T _ _ h; have := every_four (T k); omega

lemma exact_phase (k : ℕ) : bottomDepartures (T k) 0 = 4*k+1 := by
  have hn := (Tpos k).ne'
  have endpos : (st (stopTime (T k))).pos = (0,0) := by
    apply Prod.ext
    · unfold stopTime; rw [if_neg hn]; exact Thit k
    · unfold stopTime; rw [if_neg hn]; exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have hnz : stopTime (T k) ≠ 0 := by
    intro e
    rw [e] at endpos
    have : (1:ℤ)=0 := congrArg Prod.snd endpos
    omega
  have eq := count_eq (T k) 0
  rw [Tcount] at eq
  unfold bottomDepartures at eq ⊢
  generalize stopTime (T k) = t at hnz endpos eq ⊢
  cases t with
  | zero => contradiction
  | succ t =>
    obtain ⟨loc,ph⟩ := (next_landing t 0).mp endpos
    have up : dep (t+1) (0,1) = dep t (0,1)+1 := by
      simp [dep, Nat.count_succ,loc]
    omega

def R (k : ℕ) := returns (T k)

theorem balance (k : ℕ) : T k + R k = 4*k+1 :=
  (source_count (T k)).symm.trans (exact_phase k)

theorem feed (k : ℕ) (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 3) :
    sent (stopTime (T k)) (0,1) d = k := by
  have ph := exact_phase k
  unfold bottomDepartures at ph
  simp only [sent, show (1:ℤ) ≠ 0 by decide, if_false,exits,ph]
  omega

theorem R_step (k : ℕ) : R k ≤ R (k+1) ∧ R (k+1) ≤ R k+3 := by
  have := balance k
  have := balance (k+1)
  have := gaps_T k
  omega

end RotorCycles
end
noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155

def Counts (b : ℕ) : Prop :=
  ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ b

def Flow (b : ℕ) : Prop :=
  ∀ k : ℕ, |(R (2*k) : ℤ) - 2 * (R k : ℤ)| ≤ b

theorem flow_of_counts {b : ℕ} (h : Counts b) : Flow (4*b+6) := by
  intro k
  have s := balance k
  have d := balance (2*k)
  have hk := Tcount k
  have hl := Tcount (2*k)
  have q := abs_le.mp (h (T k))
  rw [abs_le]
  rcases le_total (T (2*k)) (2*T k) with z|z
  · have g := gaps z
    omega
  · have g := gaps z
    omega

theorem counts_of_flow {b : ℕ} (h : Flow b) : Counts (b+1) := by
  intro n
  let k := c n 0
  have val : c n 0 = k := rfl
  have t := Tcount k
  have pre : n < T k := by
    by_contra! hle
    have := (hits_bounds hle).1
    omega
  rw [abs_le]
  constructor
  · by_cases hz : k = 0
    · omega
    let j := k-1
    have eq : k = j+1 := by dsimp [j];omega
    have post : T j ≤ n := by
      by_contra! hlt
      have := before_T _ _ hlt
      omega
    have a := balance j
    have g := balance (2*j)
    have f := abs_le.mp (h j)
    have e := Tcount (2*j)
    rcases le_total (2*n) (T (2*j)) with z|z
    · have := (hits_bounds z).2
      omega
    · have := (hits_bounds z).1
      omega
  · have a := balance k
    have g := balance (2*k)
    have f := abs_le.mp (h k)
    have e := Tcount (2*k)
    rcases le_total (2*n) (T (2*k)) with z|z
    · have := (hits_bounds z).1
      omega
    · have := (hits_bounds z).2
      omega

theorem recode :
    (∃ b : ℕ, Counts b) ↔ (∃ b : ℕ, Flow b) :=
  ⟨fun ⟨_,h⟩ => ⟨_,flow_of_counts h⟩,fun ⟨_,h⟩ => ⟨_,counts_of_flow h⟩⟩

end RotorCycles
end


noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer RotorStacks

/-- The number of arrivals computed from an arbitrary integer departure table. -/
def A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ℕ :=
  (u (x,y+1) + 3) / 4 + (u (x-1,y) + 2) / 4 +
  (u (x,y-1) + 1) / 4 + u (x+1,y) / 4

def Table (k : ℕ) (u : ℤ × ℤ → ℕ) : Prop :=
  (∀ x : ℤ, u (x,0) = 0) ∧ u (0,1) = 4*k+1 ∧
    ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → A u x y ≤ u (x,y)

def minimum (k : ℕ) : ℕ := sInf {r | ∃ u, Table k u ∧ A u 0 1 = r}

def row (t : ℕ) (v : ℤ × ℤ) := if 1 ≤ v.2 then dep t v else 0

lemma A_mono {u w : ℤ × ℤ → ℕ} (h : u ≤ w) (x y : ℤ) : A u x y ≤ A w x y := by
  unfold A
  gcongr <;> apply h

lemma A_row (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) : A (row t) x y = incoming t x y := by
  have aux (v : ℤ × ℤ) (d : ℕ) (hv : 0 ≤ v.2) :
      sent t v d = exits (row t v) d := by
    by_cases h : v.2=0
    · simp [sent,row,h,exits_zero]
    · simp [sent,row,h,show 1 ≤ v.2 by omega]
  rw [incoming,aux _ 0 (by simp;omega),aux _ 1 (by simp;omega),aux _ 2 (by simp;omega),aux _ 3 (by simp;omega)]
  unfold exits A
  omega

def run (k : ℕ) := row (stopTime (T k))

theorem realized (k : ℕ) : Table k (run k) ∧ A (run k) 0 1 = R k := by
  refine ⟨⟨by intro x; simp [run,row],?_,?_⟩, A_row _ _ _ le_rfl⟩
  · unfold run row
    rw [if_pos (by decide)]
    exact exact_phase k
  · intro x y hy hne
    have eq := completed (T k) x y hy
    rw [if_neg (Ne.symm hne),zero_add] at eq
    rw [run,A_row _ _ _ hy,← eq,row,if_pos hy]
    exact le_rfl

/-- Compare every prefix with a supersolution. The source is controlled separately. -/
lemma domination {k : ℕ} {u : ℤ × ℤ → ℕ} (hu : Table k u)
    (t : ℕ) (ht : t ≤ stopTime (T k)) : row t ≤ u := by
  induction t with
  | zero =>
    intro v
    simp [row,dep]
  | succ t ih =>
    have ih' := ih (by omega)
    rintro ⟨x,y⟩
    by_cases hy : 1 ≤ y
    · simp only [row,if_pos hy]
      by_cases hs : (x,y) = ((0,1):ℤ × ℤ)
      · rw [hs,hu.2.1,← exact_phase]
        exact Nat.count_monotone _ ht
      by_cases e : (st t).pos=(x,y)
      · have inc := A_mono ih' x y
        rw [A_row _ _ _ hy] at inc
        have bal := conservation t x y
        rw [if_pos e, if_neg (Ne.symm hs), zero_add] at bal
        have de : dep (t+1) (x,y) = dep t (x,y)+1 := by simp [dep,Nat.count_succ,e]
        rw [de,bal]
        exact inc.trans (hu.2.2 x y hy hs)
      · have de : dep (t+1) (x,y) = dep t (x,y) := by simp [dep,Nat.count_succ,e]
        rw [de]
        simpa only [row,if_pos hy] using ih' (x,y)
    · simp [row,hy]

theorem least {k : ℕ} {u : ℤ × ℤ → ℕ} (hu : Table k u) :
    run k ≤ u ∧ R k ≤ A u 0 1 := by
  have h : run k ≤ u := domination hu _ le_rfl
  exact ⟨h, (realized k).2.symm.le.trans (A_mono h _ _)⟩

theorem minimal (k : ℕ) : minimum k = R k := by
  have h : R k ∈ {r | ∃ u, Table k u ∧ A u 0 1 = r} := ⟨run k,realized k⟩
  apply le_antisymm
  · exact Nat.sInf_le h
  · obtain ⟨u,hu,e⟩ := Nat.sInf_mem (Set.nonempty_of_mem h)
    exact (least hu).2.trans_eq e

theorem clock_test (n k : ℕ) :
    k+1 ≤ c n 0 ↔ 4*k+1 ≤ n + minimum k := by
  rw [minimal]
  have b := balance k
  constructor
  · intro h
    by_contra! z
    have := before_T k n (by omega)
    omega
  · intro h
    exact (Tspec k).trans (hits_bounds (show T k ≤ n by omega)).1

theorem static_iff :
    (∃ b : ℕ, ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ b) ↔
    (∃ b : ℕ, ∀ k : ℕ, |(minimum (2*k) : ℤ) - 2 * (minimum k : ℤ)| ≤ b) := by
  simp only [minimal]
  exact recode

end RotorCycles
end



noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer Finset
abbrev ZTable := ℤ × ℤ → ℤ

def small (z : ZTable) : Prop := ∃ S : Finset (ℤ × ℤ), ∀ v, z v ≠ 0 → v ∈ S

def ZA (z : ZTable) (x y : ℤ) : ℤ :=
  (z (x,y+1) + 3) / 4 + (z (x-1,y) + 2) / 4 +
  (z (x,y-1) + 1) / 4 + z (x+1,y) / 4

def weight (m : ℤ) (v : ℤ × ℤ) : ℤ :=
  if m%4=0 then v.2 else if m%4=1 then -v.1 else if m%4=2 then -v.2 else v.1

/-- A minimum forces equality at a single neighbor determined by the residue.
The same linear coordinate then increases at every step. -/
lemma advance (z : ZTable) (m : ℤ) (h : ∀ v, m ≤ z v) (x y : ℤ) (e : z (x,y)=m)
    (b : ZA z x y ≤ z (x,y)) :
    ∃ v, z v=m ∧ weight m (x,y) < weight m v := by
  have a := h (x,y+1)
  have c := h (x-1,y)
  have d := h (x,y-1)
  have f := h (x+1,y)
  rw [ZA,e] at b
  have p : (m+3)/4 + (m+2)/4 + (m+1)/4 + m/4 = m := by omega
  have q : (m+3)/4 ≤ (z (x,y+1)+3)/4 := by omega
  have r : (m+2)/4 ≤ (z (x-1,y)+2)/4 := by omega
  have s : (m+1)/4 ≤ (z (x,y-1)+1)/4 := by omega
  have t : m/4 ≤ z (x+1,y)/4 := by omega
  by_cases h0 : m%4=0
  · exact ⟨(x,y+1),by omega,by simp [weight,h0]⟩
  by_cases h1 : m%4=1
  · exact ⟨(x-1,y),by omega,by simp [weight,h1]⟩
  by_cases h2 : m%4=2
  · exact ⟨(x,y-1),by omega,by simp [weight,h2]⟩
  exact ⟨(x+1,y),by omega,by simp [weight,h0,h1,h2]⟩

theorem signed_nonnegative (z : ZTable) (hs : small z)
    (ha : ∀ v, v.2 ≤ 0 → 0 ≤ z v) (hp : 0 ≤ z (0,1))
    (hb : ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → ZA z x y ≤ z (x,y)) :
    ∀ v, 0 ≤ z v := by
  rintro v
  by_contra! hv
  obtain ⟨S,hS⟩ := hs
  have vi := hS v hv.ne
  obtain ⟨w,hw,hmin⟩ := exists_min_image S z ⟨v,vi⟩
  have hn := (hmin v vi).trans_lt hv
  have lo (u : ℤ × ℤ) : z w ≤ z u := by
    by_cases hu : z u=0
    · omega
    exact hmin _ (hS _ hu)
  let Q := S.filter (fun u => z u = z w)
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image Q (weight (z w))
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have e := (mem_filter.mp hxy).2
  have hy : 1 ≤ y := by
    by_contra! h
    exact (hn.not_ge (e ▸ ha (x,y) (show y ≤ 0 by omega)))
  have diff : (x,y) ≠ ((0,1):ℤ × ℤ) := by
    intro h
    rw [h] at e
    omega
  obtain ⟨u,he,hu⟩ := advance z _ lo x y e (hb _ _ hy diff)
  exact (hmax u (mem_filter.mpr ⟨hS u (by omega),he⟩)).not_gt hu

def asInt (u : ℤ × ℤ → ℕ) : ZTable := fun v => u v

lemma cast_A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ZA (asInt u) x y = (A u x y:ℤ) := by
  simp [ZA,A,asInt,Int.natCast_ediv]

def Zvalid (k : ℕ) (z : ZTable) : Prop :=
  small z ∧ (∀ v, v.2 ≤ 0 → z v=0) ∧ z (0,1)=4*k+1 ∧
  ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → ZA z x y ≤ z (x,y)

theorem signed_least {k : ℕ} {z : ZTable} (hz : Zvalid k z) :
    asInt (run k) ≤ z ∧ (R k:ℤ) ≤ ZA z 0 1 := by
  have h := signed_nonnegative z hz.1 (fun v hv => (hz.2.1 v hv).ge)
    (by rw [hz.2.2.1]; omega) hz.2.2.2
  let u : ℤ × ℤ → ℕ := fun v => (z v).toNat
  have e : asInt u = z := funext (fun v => Int.toNat_of_nonneg (h v))
  have b : Table k u := by
    refine ⟨?_,?_,?_⟩
    · intro x; simp [u,hz.2.1 (x,0) le_rfl]
    · dsimp [u]; rw [hz.2.2.1]; omega
    · intro x y hy he
      have hh := hz.2.2.2 x y hy he
      rw [← e,cast_A] at hh
      exact_mod_cast (show (A u x y:ℤ) ≤ (u (x,y):ℤ) from hh)
  rw [← e,cast_A]
  refine ⟨fun v => ?_,by exact_mod_cast (least b).2⟩
  unfold asInt
  exact Int.ofNat_le.mpr ((least b).1 v)

lemma run_small (k : ℕ) : small (asInt (run k)) := by
  let n := stopTime (T k)
  refine ⟨(range n).image (fun i => (st i).pos), ?_⟩
  intro v hv
  change ((row n v : ℕ):ℤ) ≠ 0 at hv
  have d : dep n v ≠ 0 := by
    intro e
    simp [row,e] at hv
  unfold dep at d
  rw [Nat.count_eq_card_filter_range] at d
  obtain ⟨i,h⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
  exact mem_image.mpr ⟨i, (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem run_valid (k : ℕ) : Zvalid k (asInt (run k)) := by
  refine ⟨run_small k,?_,?_,?_⟩
  · intro v hv; simp [asInt,run,row,show ¬ 1 ≤ v.2 by omega]
  · unfold asInt
    exact_mod_cast (realized k).1.2.1
  · intro x y hy hne
    rw [cast_A]
    unfold asInt
    exact_mod_cast (realized k).1.2.2 x y hy hne

end RotorCycles
end

noncomputable section
namespace RotorCycles
open Finset

def pos (a b : ℤ) := max (a-b) 0
def edge (z w : ZTable) (d : ℤ) (v : ℤ × ℤ) :=
  pos ((z v+d)/4) ((w v+d)/4)

lemma split_sum (a : ℤ) : (a+3)/4 + (a+2)/4 + (a+1)/4 + (a+0)/4 = a := by omega

lemma pos_lo {x y : ℤ} (h : x ≤ y) (d : ℤ) :
    pos ((x+d)/4) ((y+d)/4) = 0 := max_eq_right (by omega)

lemma pos_hi {x y : ℤ} (h : y ≤ x) (d : ℤ) :
    pos ((x+d)/4) ((y+d)/4) = (x+d)/4 - (y+d)/4 := max_eq_left (by omega)

lemma edge_total (z w : ZTable) (v : ℤ × ℤ) :
    edge z w 3 v + edge z w 2 v + edge z w 1 v + edge z w 0 v = pos (z v) (w v) := by
  unfold edge
  rcases le_total (z v) (w v) with h|h
  · simp only [pos_lo h]
    unfold pos
    omega
  · simp only [pos_hi h]
    rw [pos,max_eq_left (sub_nonneg.mpr h)]
    linear_combination split_sum (z v) - split_sum (w v)

lemma pos_add (a b c d : ℤ) : pos (a+b) (c+d) ≤ pos a c + pos b d := by
  unfold pos
  omega

lemma translated_le (z w : ZTable) (S : Finset (ℤ × ℤ))
    (hs : ∀ v, z v ≠ w v → v ∈ S) (d : ℤ) (e : ℤ × ℤ) :
    (∑ v ∈ S, edge z w d (v+e)) ≤ ∑ v ∈ S, edge z w d v := by
  let f := edge z w d
  let Y := S.image (fun v => v+e)
  have inj : Set.InjOn (fun v => v+e) (S: Set (ℤ × ℤ)) :=
    fun _ _ _ _ h => add_right_cancel h
  have inc : ∑ v ∈ Y, f v ≤ ∑ v ∈ S ∪ Y, f v :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => le_max_right _ _)
  have eq : ∑ v ∈ S, f v = ∑ v ∈ S ∪ Y, f v := by
    apply sum_subset subset_union_left
    intro v _ hv
    have h : z v = w v := by by_contra h; exact hv (hs v h)
    simp [f,edge,h,pos]
  rw [← eq] at inc
  unfold Y at inc
  rw [sum_image inj] at inc
  exact inc

lemma cut_sum (z w : ZTable) (S : Finset (ℤ × ℤ))
    (hs : ∀ v, z v ≠ w v → v ∈ S) :
    (∑ v ∈ S, pos (ZA z v.1 v.2) (ZA w v.1 v.2)) ≤ ∑ v ∈ S, pos (z v) (w v) := by
  calc
    _ ≤ ∑ v ∈ S, (edge z w 3 (v+(0,1)) + edge z w 2 (v+(-1,0)) +
          edge z w 1 (v+(0,-1)) + edge z w 0 (v+(1,0))) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ _
      simp only [ZA, edge, Prod.mk_add_mk,add_zero,
        show x + -1 = x-1 by omega,show y + -1 = y-1 by omega]
      apply (pos_add _ _ _ _).trans
      apply add_le_add _ le_rfl
      apply (pos_add _ _ _ _).trans
      exact add_le_add (pos_add _ _ _ _) le_rfl
    _ ≤ ∑ v ∈ S, (edge z w 3 v + edge z w 2 v + edge z w 1 v + edge z w 0 v) := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (translated_le z w S hs _ _)
        (translated_le z w S hs _ _)) (translated_le z w S hs _ _)) (translated_le z w S hs _ _)
    _ = _ := by simp only [edge_total]

/-- On the punctured half-plane compare any two compact signed tables by a cut.
The comparison assumption is needed only where the first table is larger. -/
theorem cut {z w : ZTable} (hz : small z) (hw : small w)
    (base : ∀ v, v.2 ≤ 0 → z v ≤ w v) (source : z (0,1) ≤ w (0,1))
    (h : ∀ v, 1 ≤ v.2 → v ≠ (0,1) → w v < z v →
        z v - w v ≤ ZA z v.1 v.2 - ZA w v.1 v.2) :
    ZA z 0 1 ≤ ZA w 0 1 := by
  obtain ⟨S,hS⟩ := hz
  obtain ⟨Y,hY⟩ := hw
  let D := insert ((0,1):ℤ × ℤ) (S ∪ Y)
  have hd (v : ℤ × ℤ) (e : z v ≠ w v) : v ∈ D := by
    apply mem_insert_of_mem
    by_cases hc : z v = 0
    · exact mem_union.mpr (.inr (hY v (by omega)))
    · exact mem_union.mpr (.inl (hS v hc))
  by_contra! bad
  apply (cut_sum z w D hd).not_gt
  apply sum_lt_sum
  · intro v _
    unfold pos
    apply max_le
    · by_cases g : w v < z v
      · have p : 1 ≤ v.2 := by
          by_contra! e
          exact g.not_ge (base v (by omega))
        have q : v ≠ (0,1) := by intro a; rw [a] at g; exact g.not_ge source
        exact (h v p q g).trans (le_max_left _ _)
      · exact le_trans (by omega : z v - w v ≤ 0) (le_max_right _ _)
    · exact le_max_right _ _
  · refine ⟨(0,1),mem_insert_self _ _,?_⟩
    change pos (z (0,1)) (w (0,1)) < pos (ZA z 0 1) (ZA w 0 1)
    unfold pos
    omega

end RotorCycles
end




noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer RotorStacks Finset

def injection (n : ℕ) (x y : ℤ) : ℤ :=
  if (x,y) = (0,1) then n else 0

def Balanced (n : ℕ) (z : ZTable) : Prop :=
  small z ∧ (∀ v, v.2 ≤ 0 → z v = 0) ∧
    ∀ x y : ℤ, 1 ≤ y → z (x,y) = injection n x y + ZA z x y

def realTable (n : ℕ) := asInt (row (stopTime n))

lemma actual (n : ℕ) : Balanced n (realTable n) := by
  refine ⟨?_,?_,?_⟩
  · let t := stopTime n
    refine ⟨(range t).image (fun i => (st i).pos), ?_⟩
    intro v hv
    change ((row t v : ℕ):ℤ) ≠ 0 at hv
    have d : dep t v ≠ 0 := by intro e; simp [row,e] at hv
    unfold dep at d
    rw [Nat.count_eq_card_filter_range] at d
    obtain ⟨i,h⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
    exact mem_image.mpr ⟨i, (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  · intro v hv; simp [realTable,asInt,row,show ¬ 1 ≤ v.2 by omega]
  · intro x y hy
    rw [realTable,cast_A,A_row _ _ _ hy,asInt,row,if_pos hy,injection]
    have h := congrArg (fun m : ℕ => (m:ℤ)) (completed n x y hy)
    push_cast at h
    simpa only [odometer,eq_comm] using h

/-- The contraction used for the source applies at every absorbing vertex. -/
lemma boundary_le {n : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced n w)
    (m : ℤ) : ZA z m 0 ≤ ZA w m 0 := by
  obtain ⟨S,hS⟩ := hz.1
  obtain ⟨Y,hY⟩ := hw.1
  let D := insert ((m,0):ℤ × ℤ) (S ∪ Y)
  have hd (v : ℤ × ℤ) (e : z v ≠ w v) : v ∈ D := by
    apply mem_insert_of_mem
    by_cases hc : z v = 0
    · exact mem_union.mpr (.inr (hY v (by omega)))
    · exact mem_union.mpr (.inl (hS v hc))
  by_contra! bad
  apply (cut_sum z w D hd).not_gt
  apply sum_lt_sum
  · rintro ⟨x,y⟩ _
    by_cases p : 1 ≤ y
    · rw [hz.2.2 x y p,hw.2.2 x y p]
      simp [pos]
    · rw [hz.2.1 _ (show y ≤ 0 by omega),hw.2.1 _ (show y ≤ 0 by omega)]
      simp [pos]
  · refine ⟨(m,0),mem_insert_self _ _,?_⟩
    change pos (z (m,0)) (w (m,0)) < pos (ZA z m 0) (ZA w m 0)
    rw [hz.2.1 _ le_rfl,hw.2.1 _ le_rfl]
    unfold pos
    omega

lemma floor_ZA {z : ZTable} (h : ∀ v, v.2 ≤ 0 → z v=0) (m : ℤ) :
    ZA z m 0 = (z (m,1)+3)/4 := by
  simp [ZA,h (m-1,0) le_rfl,h (m+1,0) le_rfl,h (m,-1) (show (-1:ℤ) ≤ 0 by decide)]

theorem boundary_count {n : ℕ} {z : ZTable} (hz : Balanced n z) (m : ℤ) :
    (z (m,1)+3)/4 = (c n m:ℤ) := by
  have g := le_antisymm (boundary_le hz (actual n) m) (boundary_le (actual n) hz m)
  rw [floor_ZA hz.2.1,floor_ZA (actual n).2.1] at g
  rw [g,count_eq n m]
  simp [realTable,asInt,row,bottomDepartures,Int.natCast_ediv]

end RotorCycles
end


noncomputable section
namespace RotorCycles
open Finset OMA.S_oeis_a402155

/-- The radius H is a bound on a finite digit array, not an absorbing boundary. -/
def Digits (H : ℕ) (d : ZTable) : Prop :=
  (∀ v, 0 ≤ d v ∧ d v < 4) ∧
  ∀ v, d v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H

def down (d b : ZTable) (x y : ℤ) : ℤ :=
  4*b (x,y) - b (x,y+1) - b (x-1,y) - b (x+1,y) + d (x,y) - ZA d x y

def sweep (d : ZTable) : ℕ → ZTable
  | 0 => fun _ => 0
  | t+1 => fun v => down d (sweep d t) v.1 (v.2+1)

def book (H : ℕ) (d : ZTable) : ZTable := sweep d (H+1)

/-- One complete turn contributes one unit in every direction. -/
lemma split_ZA (d b : ZTable) (x y : ℤ) :
    ZA (fun v => 4*b v + d v) x y =
    b (x,y+1)+b (x-1,y)+b (x,y-1)+b (x+1,y)+ZA d x y := by
  have f (i j k : ℤ) : (4*i+j+k)/4 = i + (j+k)/4 := by omega
  unfold ZA
  simp only [f]
  have g (i j : ℤ) : (4*i+j)/4 = i+j/4 := by omega
  rw [g]
  ring

lemma zero_down (d b : ZTable) (x y : ℤ)
    (hb : ∀ v, x-1 ≤ v.1 → v.1 ≤ x+1 → y ≤ v.2 → b v = 0)
    (hd : ∀ v, x-1 ≤ v.1 → v.1 ≤ x+1 → y-1 ≤ v.2 → d v = 0) :
    down d b x y = 0 := by
  have h0 := hb (x,y) (by simp) (by simp) le_rfl
  have h1 := hb (x,y+1) (by simp) (by simp) (by simp)
  have h2 := hb (x-1,y) le_rfl (by simp;omega) le_rfl
  have h3 := hb (x+1,y) (by simp;omega) le_rfl le_rfl
  have a0 := hd (x,y) (by simp) (by simp) (by simp)
  have a1 := hd (x,y+1) (by simp) (by simp) (by simp;omega)
  have a2 := hd (x-1,y) le_rfl (by simp;omega) (by simp)
  have a3 := hd (x+1,y) (by simp;omega) le_rfl (by simp)
  have a4 := hd (x,y-1) (by simp) (by simp) le_rfl
  norm_num [down,ZA,h0,h1,h2,h3,a0,a1,a2,a3,a4]

lemma support_sweep {H : ℕ} {d : ZTable} (hd : Digits H d) (t : ℕ) (v : ℤ × ℤ)
    (e : sweep d t v ≠ 0) :
    -(H:ℤ)-t ≤ v.1 ∧ v.1 ≤ H+(t:ℤ) ∧ v.2 ≤ H := by
  induction t generalizing v with
  | zero => exact (e rfl).elim
  | succ t ih =>
    by_contra bad
    apply e
    rw [sweep]
    apply zero_down
    · intro w l r y
      by_contra ne
      have := ih w ne
      omega
    · intro w l r y
      by_contra ne
      have := hd.2 w ne
      omega

lemma stable_sweep {H : ℕ} {d : ZTable} (hd : Digits H d) (t : ℕ)
    (v : ℤ × ℤ) (high : (H:ℤ) < v.2 + t) :
    sweep d (t+1) v = sweep d t v := by
  induction t generalizing v with
  | zero =>
    by_contra h
    have b := support_sweep hd 1 v (by simpa only [sweep] using h)
    omega
  | succ t ih =>
    change down d (sweep d (t+1)) v.1 (v.2+1) = down d (sweep d t) v.1 (v.2+1)
    unfold down
    rw [ih _ (by simp only;omega), ih _ (by simp only;omega),
        ih _ (by simp only;omega), ih _ (by simp only;omega)]

theorem recurrence {H : ℕ} {d : ZTable} (hd : Digits H d) (x y : ℤ) (hy : 1 ≤ y) :
    book H d (x,y-1) = down d (book H d) x y := by
  unfold book
  rw [← stable_sweep hd (H+1) (x,y-1) (by simp only;omega)]
  change down d (sweep d (H+1)) x (y-1+1) = _
  rw [sub_add_cancel]

def Decode (n H : ℕ) (d : ZTable) : Prop :=
  Digits H d ∧ ∀ x : ℤ, book H d (x,0) = if x=0 then (n:ℤ) else 0

def above (b : ZTable) : ZTable := fun v => if 1 ≤ v.2 then b v else 0
def guess (H : ℕ) (d : ZTable) : ZTable := fun v => 4*above (book H d) v + d v

lemma decode_balanced {n H : ℕ} {d : ZTable} (h : Decode n H d) :
    Balanced n (guess H d) := by
  have limit (v : ℤ × ℤ) (hv : v.2 ≤ 0) : guess H d v = 0 := by
    have z : d v=0 := by by_contra ne; have := h.1.2 _ ne;omega
    simp [guess,above,z,show ¬ 1 ≤ v.2 by omega]
  refine ⟨?_,limit,?_⟩
  · let X := (2:ℤ)*H+1
    refine ⟨Icc (-X) X ×ˢ Icc 1 (H:ℤ),?_⟩
    intro v hv
    have hy : 1 ≤ v.2 := by by_contra! e;exact hv (limit _ (by omega))
    simp only [mem_product,mem_Icc,X]
    by_cases a : d v=0
    · have b : sweep d (H+1) v ≠ 0 := by
        intro b
        simp [guess,above,hy,book,a,b] at hv
      have := support_sweep h.1 _ _ b
      omega
    · have := h.1.2 _ a
      omega
  · intro x y hy
    let b := book H d
    have low : above b (x,y-1) + injection n x y = b (x,y-1) := by
      rcases hy.eq_or_lt with e|e
      · subst y
        simp [above,injection,b,h.2]
      · simp [above,injection,show 1 ≤ y-1 by omega,show y ≠ 1 by omega]
    have step := recurrence h.1 x y hy
    change 4*above b (x,y) + d (x,y) =
      injection n x y + ZA (fun v => 4*above b v + d v) x y
    rw [split_ZA]
    have cut (i j : ℤ) (p : 1 ≤ j) : above b (i,j)=b (i,j) := if_pos p
    rw [cut _ _ hy,cut x (y+1) (by omega),cut (x-1) _ hy,cut (x+1) _ hy]
    change b (x,y-1) = down d b x y at step
    unfold down at step
    linarith only [low,step]

def exitValue (H : ℕ) (d : ZTable) (m : ℤ) :=
  book H d (m,1) + (d (m,1)+3)/4

theorem readout {n H : ℕ} {d : ZTable} (h : Decode n H d) (m : ℤ) :
    exitValue H d m = (c n m:ℤ) := by
  rw [← boundary_count (decode_balanced h)]
  simp only [guess,above,le_refl,if_true,exitValue]
  omega

end RotorCycles
end

/-!
Acyclicity at the actual stopping times, including the unvisited sites.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
The stopping times, stack formulas and return proof in Readout.lean use
@kamn's PR 188176. See that file for the original credits.
-/
noncomputable section
namespace RotorDual
open Finset Compass RotorDepartures RotorOdometer RotorReturns RotorCycles
open OMA.S_oeis_a402155

def U (n : ℕ) := row (stopTime n)
def flow (n : ℕ) := J (U n)

def stamp (R : ℤ) (v : Pt) : ℕ → ℤ
  | 0 => -R-v.1
  | t+1 => if (st t).pos = v then (t:ℤ)+1 else stamp R v t

theorem last_spec (R : ℤ) (v : Pt) (T : ℕ) :
    (dep T v = 0 ∧ stamp R v T = -R-v.1) ∨
    ∃ t < T, (st t).pos = v ∧ dep T v = dep t v + 1 ∧ stamp R v T = (t:ℤ)+1 := by
  induction T with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ T ih =>
    by_cases h : (st T).pos = v
    · exact Or.inr ⟨T,by omega,h,by simp [dep,Nat.count_succ,h],by simp [stamp,h]⟩
    · rw [show dep (T+1) v = dep T v by simp [dep,Nat.count_succ,h],stamp,if_neg h]
      rcases ih with a|⟨t,ht,x,y,z⟩
      · exact Or.inl a
      · exact Or.inr ⟨t,by omega,x,y,z⟩

theorem stamp_ge (R : ℤ) {v : Pt} {t T : ℕ} (ht : t < T) (h : (st t).pos = v) :
    (t:ℤ)+1 ≤ stamp R v T := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [stamp]
    split
    · omega
    · rename_i ne
      have neq : t ≠ T := fun eq => ne (eq ▸ h)
      exact ih (by omega)

lemma step_last (t : ℕ) {v : Pt} (hv : 1 ≤ v.2) (h : (st t).pos = v) :
    (st (t+1)).pos = neighbor v (lastDir true (dep t v+1)) := by
  have hz : v.2 ≠ 0 := by omega
  rw [next_eq,step,if_neg (by rw [h]; exact hz)]
  simp only [h,phase_eq t v hz]
  rcases v with ⟨x,y⟩
  have hn := Nat.mod_lt (dep t (x,y)) (by decide : 0 < 4)
  interval_cases e : dep t (x,y)%4 <;>
    simp [dir,lastDir,Nat.add_mod,neighbor,e,Prod.mk_add_mk,sub_eq_add_neg]

theorem ordered (n : ℕ) (R : ℤ) :
    Ranked R (fun v => lastDir true (U n v)) (fun v => stamp R v (stopTime n)) := by
  intro v hv hw
  dsimp only at hw ⊢
  have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
  have eu : U n v = dep (stopTime n) v := if_pos hy
  rcases last_spec R v (stopTime n) with ⟨hd,hs⟩|⟨t,ht,h,hd,hs⟩
  · have w : neighbor v (lastDir true (U n v)) = (v.1-1,v.2) := by
      rw [eu,hd]; rfl
    rw [w,hs]
    have hx : 1-R ≤ v.1 := (mem_Icc.mp (mem_product.mp hv).1).1
    rcases last_spec R (v.1-1,v.2) (stopTime n) with ⟨_,e⟩|⟨j,_,_,_,e⟩
    · rw [e]; dsimp; omega
    · rw [e]; omega
  · have next : (st (t+1)).pos = neighbor v (lastDir true (U n v)) := by
      rw [eu,hd,step_last t hy h]
    have lt : t+1 < stopTime n := by
      by_contra! bad
      have eq : t+1 = stopTime n := by omega
      have hp : 1 ≤ (st (stopTime n)).pos.2 := by
        rw [← eq,next]; exact (mem_Icc.mp (mem_product.mp hw).2).1
      have hn : n ≠ 0 := by intro hn; simp [hn,stopTime] at ht
      have floor : (st (stopTime n)).pos.2 = 0 := by
        rw [stopTime,if_neg hn]
        exact Nat.nth_mem_of_infinite infinitely_many_landings _
      omega
    rw [hs]
    exact lt_of_lt_of_le (by omega) (stamp_ge R lt next)

/-- Strict gain for the actual current, without an assumed forest. -/
theorem actual_gain {n : ℕ} {R : ℤ} (hR : 1 ≤ R) (hu : Supported R (U n))
    {ψ : Pt → ℤ} (h : Vanish R ψ) {r : Pt} (hr : r ∈ faces R) :
    2 * ψ r + excess R ψ ≤ gain R (flow n) ψ :=
  strict_gain hR hu (ordered n R) h hr

theorem floor_flow (n : ℕ) (x : ℤ) :
    flow n (true,x-1,0) = (c n x : ℤ) := by
  rw [flow,southJ,sub_add_cancel]
  have h := boundary_count (actual n) x
  change ((U n (x,1):ℤ)+3)/4 = _ at h
  have a : U n (x,0) = 0 := by simp [U,row]
  norm_num [h,a]

theorem divergence (n : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    flow n (false,x,y-1) - flow n (false,x-1,y-1)
    + flow n (true,x-1,y-1) - flow n (true,x-1,y) = injection n x y := by
  let z := realTable n
  have eq := (actual n).2.2 x y hy
  have self := split_sum (z (x,y))
  simp only [flow,eastJ,southJ,sub_add_cancel]
  unfold ZA at eq
  change (z (x,y)+2)/4 - z (x+1,y)/4 - ((z (x-1,y)+2)/4 - z (x,y)/4)
      + ((z (x,y)+3)/4 - (z (x,y-1)+1)/4) -
        ((z (x,y+1)+3)/4 - (z (x,y)+1)/4) = _
  rw [add_zero] at self
  change z (x,y) = injection n x y + ((z (x,y+1)+3)/4 + (z (x-1,y)+2)/4 +
    (z (x,y-1)+1)/4 + z (x+1,y)/4) at eq
  linarith only [eq,self]

/-- Empty collar. The integer radius is a book-keeping device, never an
absorbing side condition on the walk. -/
def Fits (R : ℤ) (n : ℕ) : Prop :=
  2 ≤ R ∧ ∀ p, U n p ≠ 0 → 1-R < p.1 ∧ p.1 < R ∧ 1 ≤ p.2 ∧ p.2 < R

lemma fits_support {R : ℤ} {n : ℕ} (b : Fits R n) : Supported R (U n) := by
  intro v h
  by_contra ne
  have g := b.2 _ ne
  exact h (by simp only [verts,mem_product,mem_Icc]; omega)

theorem large (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, Fits R n := by
  obtain ⟨S,hS⟩ := (actual n).1
  let size (p : Pt) := |p.1| + |p.2| + 2
  obtain ⟨q,_,maximal⟩ := exists_max_image (insert ((0,0):Pt) S) size
    ⟨(0,0),mem_insert_self _ _⟩
  refine ⟨size q,fun R hR => ⟨?_,?_⟩⟩
  · have := maximal _ (mem_insert_self _ _)
    norm_num [size] at this hR
    omega
  · intro p hp
    have he : realTable n p ≠ 0 := by
      change (U n p:ℤ) ≠ 0
      exact_mod_cast hp
    have hy : 1 ≤ p.2 := by by_contra hn; simp [U,row,hn] at hp
    have le := (maximal p (mem_insert_of_mem (hS p he))).trans hR
    unfold size at le
    have a := le_abs_self p.1
    have b := neg_le_abs p.1
    have c := le_abs_self p.2
    omega

end RotorDual
end

/-!
A two-time estimate for the full south-first trajectory.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset RotorCycles OMA.S_oeis_a402155

variable {R : ℤ} {i j : ℕ}

def correction (i j : ℕ) (e : Edge) :=
  flow j e - flow i e - baseCurrent ((j:ℤ)-i) e

def stream (R : ℤ) (i j : ℕ) := sheet R (correction i j)

theorem divergence_shift (n : ℕ) (x y : ℤ) (hy : 0 ≤ y) :
    flow n (false,x+1,y) - flow n (false,x,y)
      + flow n (true,x,y) - flow n (true,x,y+1) = baseCurrent n (true,x,y) := by
  have eq := divergence n (x+1) (y+1) (by omega)
  simp only [add_sub_cancel_right] at eq
  rw [eq]
  unfold injection baseCurrent direct
  simp [show x+1=0 ↔ x = -1 by omega]

lemma top_flow (b : Fits R i) (x : ℤ) : flow i (true,x,R) = 0 := by
  have z (v : Pt) (h : R ≤ v.2) : U i v = 0 := by
    by_contra ne
    exact (b.2 v ne).2.2.2.not_ge h
  rw [flow,southJ,z _ (by simp),z _ le_rfl]
  decide

lemma side_flow (b : Fits R i) (x y : ℤ) (h : x = -R ∨ x = R) :
    flow i (false,x,y) = 0 := by
  have z (v : Pt) (a : v.1 ≤ 1-R ∨ R ≤ v.1) : U i v = 0 := by
    by_contra ne
    have := b.2 v ne
    omega
  rw [flow,eastJ,z _ (by simp only; omega),z _ (by simp only; omega)]
  decide

lemma close (bi : Fits R i) (bj : Fits R j) : Closed R (correction i j) := by
  have hR := bi.1
  constructor
  · intro x y hy
    have z (k x : ℤ) : baseCurrent k (false,x,y) = 0 := rfl
    have z' (k : ℤ) : baseCurrent k (true,x,y+1) = 0 := by
      simp [baseCurrent,direct,show y+1 ≠ 0 by omega]
    have linear : baseCurrent ((j:ℤ)-i) (true,x,y) =
        baseCurrent j (true,x,y) - baseCurrent i (true,x,y) := by
      unfold baseCurrent; split <;> ring
    simp only [correction,z,z',linear]
    linarith only [divergence_shift j x y hy,divergence_shift i x y hy]
  · constructor
    · intro x
      simp [correction,top_flow bi,top_flow bj,baseCurrent,direct,show R ≠ 0 by omega]
    · intro x y h
      simp [correction,side_flow bi _ _ h,side_flow bj _ _ h,baseCurrent,direct]

theorem connect (bi : Fits R i) (bj : Fits R j) :
    Connects R (flow i) (flow j) ((j:ℤ)-i) (stream R i j) :=
  ⟨vanish_sheet (close bi bj),integrating (close bi bj)⟩

theorem direct_flow (i : ℕ) : flow i direct = (c i 0:ℤ) := by
  simpa [direct] using floor_flow i 0

theorem two_time (bi : Fits R i) (bj : Fits R j) {r s : Pt}
    (hr : r ∈ faces R) (hs : s ∈ faces R) :
    2*((j:ℤ)-i)*c j 0 - ((j:ℤ)-i)^2 + 2*stream R i j r + excess R (stream R i j)
      ≤ energy R (flow j) - energy R (flow i) ∧
    energy R (flow j) - energy R (flow i)
      ≤ 2*((j:ℤ)-i)*c i 0 + ((j:ℤ)-i)^2 + 2*stream R i j s - excess R (stream R i j) := by
  have v := variation (show 1 ≤ R from le_trans (by decide) bi.1)
    (fits_support bi) (fits_support bj) (ordered i R) (ordered j R) (connect bi bj) hr hs
  rw [← direct_flow,← direct_flow]
  exact v

theorem oscillation (bi : Fits R i) (bj : Fits R j) {r s : Pt}
    (hr : r ∈ faces R) (hs : s ∈ faces R) :
    stream R i j r - stream R i j s + excess R (stream R i j) ≤
      ((j:ℤ)-i) * ((j:ℤ)-i-((c j 0:ℤ)-c i 0)) := by
  obtain ⟨u,v⟩ := two_time bi bj hr hs
  linarith only [u,v]

theorem landing_step (n : ℕ) (x : ℤ) :
    (c (n+1) x:ℤ) - c n x = if a (n+1)=x then 1 else 0 := by
  have u : c (n+1) x = c n x + if a (n+1)=x then 1 else 0 := by
    simp only [c,card_filter]
    rw [sum_Icc_succ_top (by omega)]
  rw [u]
  split <;> simp

theorem floor_change (bi : Fits R i) (bj : Fits R (i+1)) (x : ℤ)
    (hl : -R ≤ x) (hr : x < R) :
    stream R i (i+1) (x+1,0) - stream R i (i+1) (x,0) =
      (if a (i+1)=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0 := by
  have m : (true,x,(0:ℤ)) ∈ edges R := by
    have := bi.1
    simp [edges,hedges,vedges]
    omega
  have z (n : ℕ) : flow n (true,x,0) = (c n (x+1):ℤ) := by
    simpa using floor_flow n (x+1)
  have eq := (connect bi bj).2 _ m
  rw [z,z,landing_step] at eq
  change stream R i (i+1) (x+1,0) - stream R i (i+1) (x,0) = _ at eq
  rw [eq]
  simp [baseCurrent,direct,show x+1=0 ↔ x=-1 by omega]

end RotorDual
end

/-!
Exact one-walker current and energy increments for A402155.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ}

def posMark (m : ℤ) : ℤ := if 0 < m then 1 else 0
def negMark (m : ℤ) : ℤ := if m < 0 then 1 else 0

theorem centers (bi : Fits R n) (bj : Fits R (n+1)) :
    stream R n (n+1) (-1,0) = negMark (a (n+1)) ∧
    stream R n (n+1) (0,0) = -posMark (a (n+1)) := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  have eq := floor_change bi bj (-1) (by omega) (by omega)
  norm_num at eq
  have b := floor_change bi bj
  have hv := (connect bi bj).1
  unfold negMark posMark
  rcases le_total (a (n+1)) 0 with a|a
  · have t := rightGround hR hv b a
    split_ifs <;> omega
  · have t := leftGround hR hv b a
    split_ifs <;> omega

lemma left_face (hR : 1 ≤ R) : ((-1,0):Pt) ∈ faces R := by simp [faces]; omega
lemma right_face (hR : 1 ≤ R) : ((0,0):Pt) ∈ faces R := by simp [faces]; omega

theorem exact_step (bi : Fits R n) (bj : Fits R (n+1)) :
    energy R (flow (n+1)) - energy R (flow n) =
      2*(c n 0:ℤ) + 1 - 2*posMark (a (n+1)) ∧
    excess R (stream R n (n+1)) = 0 := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  obtain ⟨u,v⟩ := two_time bi bj (left_face hR) (right_face hR)
  obtain ⟨l,r⟩ := centers bi bj
  have d := landing_step n 0
  have z := excess_nonneg R (stream R n (n+1))
  have p : ((↑(n+1):ℤ)-n) = 1 := by omega
  rw [p,l] at u
  rw [p,r] at v
  unfold posMark negMark at *
  split_ifs at * <;> omega

/-- The two central faces give both extrema of the one-walker stream. -/
theorem step_range (bi : Fits R n) (bj : Fits R (n+1)) (p : Pt) (hp : p ∈ faces R) :
    -posMark (a (n+1)) ≤ stream R n (n+1) p ∧
    stream R n (n+1) p ≤ negMark (a (n+1)) := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  have u := oscillation bi bj (left_face hR) hp
  have v := oscillation bi bj hp (right_face hR)
  obtain ⟨l,r⟩ := centers bi bj
  have d := landing_step n 0
  have z := excess_nonneg R (stream R n (n+1))
  have q : ((↑(n+1):ℤ)-n) = 1 := by omega
  rw [q,l] at u
  rw [q,r] at v
  unfold posMark negMark at *
  split_ifs at * <;> omega

lemma ends {e : Edge} (he : e ∈ edges R) : e.2 ∈ faces R ∧ edgeTip e ∈ faces R := by
  rcases e with ⟨d,x,y⟩
  cases d <;> simp [edges,hedges,vedges,faces,edgeTip] at he ⊢ <;> omega

lemma outside {u : Pt → ℕ} (hu : Supported R u) {e : Edge} (he : e ∉ edges R) :
    J u e = 0 := by
  have nil (d : Compass) : stake u d e = 0 := by
    rw [stake]
    split
    · rename_i ht
      have a : org e d ∉ verts R := by
        intro h
        have id : incident (org e d) d = e := by
          rcases e with ⟨b,x,y⟩
          cases d <;> simp [along,incident,org,sw,se,nw] at ht ⊢ <;> simp [ht]
        exact he (id ▸ incident_mem h d)
      rw [hu _ a]
      cases d <;> decide
    · rfl
  simp [J,nil]

theorem one_edge (n : ℕ) (e : Edge) :
    |flow (n+1) e - flow n e| ≤ 1 ∧
    (a (n+1) = 0 → flow (n+1) e - flow n e = baseCurrent 1 e) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := large (n+1)
  let R := max b d
  have bi := hb R (le_max_left _ _)
  have bj := hd R (le_max_right _ _)
  by_cases hm : e = direct
  · subst e
    rw [direct_flow,direct_flow,landing_step]
    simp only [baseCurrent,if_true]
    split <;> simp_all
  have em : baseCurrent 1 e = 0 := if_neg hm
  rw [em]
  by_cases h : e ∈ edges R
  · have z := (connect bi bj).2 e h
    rw [baseCurrent,if_neg hm,sub_zero,diff] at z
    obtain ⟨u,v⟩ := ends h
    have l := step_range bi bj _ u
    have r := step_range bi bj _ v
    rw [← z,abs_le]
    unfold posMark negMark at l r
    split_ifs at * <;> omega
  · rw [flow,flow,outside (fits_support bi) h,outside (fits_support bj) h]
    simp

/-- Total energy on the infinite half-plane, defined without choosing a box. -/
def E (n : ℕ) : ℤ := ∑ᶠ e : Edge, (flow n e ^ 2 - bias e * flow n e)

theorem total (b : Fits R n) : E n = energy R (flow n) := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra h
  have z : flow n e = 0 := outside (fits_support b) h
  exact he (by simp [z])

theorem increment (n : ℕ) :
    E (n+1) - E n = 2*(c n 0:ℤ) + 1 - 2*posMark (a (n+1)) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := large (n+1)
  have bi := hb (max b d) (le_max_left _ _)
  have bj := hd (max b d) (le_max_right _ _)
  rw [total bi,total bj]
  exact (exact_step bi bj).1

theorem integral (N : ℕ) : E N =
    2*(∑ n ∈ range N, (c n 0:ℤ)) + N - 2*(∑ n ∈ range N, posMark (a (n+1))) := by
  induction N with
  | zero =>
    have z : ∀ v, U 0 v = 0 := by intro v; simp [U,RotorCycles.row,RotorOdometer.stopTime,RotorDepartures.dep]
    have empty (e : Edge) : flow 0 e = 0 := by
      simp [flow,J,stake,z,paid]
    simp [E,empty]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    have := increment n
    omega

end RotorDual
end

/-!
The actual extremal stream and a simultaneous integer response estimate.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
This extends the free-sink variational principle of Ho2ru (Left to Solve
note 2743439) with a canonical choice and a response to arbitrary edge data.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ} {z : Pt → ℤ} {w : Edge → ℤ}

def candidate (n : ℕ) (w : Edge → ℤ) (z : Pt → ℤ) (e : Edge) :=
  baseCurrent n e + w e + diff z e

def values (R : ℤ) (n : ℕ) (w : Edge → ℤ) : Set ℤ :=
  {p | ∃ z : Pt → ℤ, Vanish R z ∧ energy R (candidate n w z) = p}

def price (R : ℤ) (n : ℕ) (w : Edge → ℤ) := sInf (values R n w)
def linearCost (R : ℤ) (n : ℕ) (w : Edge → ℤ) :=
  ∑ e ∈ edges R, (2 * flow n e - bias e) * w e
def quad (R : ℤ) (w : Edge → ℤ) := ∑ e ∈ edges R, w e ^ 2

lemma nonempty (R : ℤ) (n : ℕ) (w : Edge → ℤ) : (values R n w).Nonempty :=
  ⟨_,0,fun _ _ _ => rfl,rfl⟩

lemma lower_zero (R : ℤ) (n : ℕ) (w : Edge → ℤ) :
    0 ∈ lowerBounds (values R n w) := by
  rintro _ ⟨z,_,rfl⟩
  apply sum_nonneg
  intro e _
  generalize candidate n w z e = t
  unfold bias
  split
  · simpa using sq_nonneg t
  · have h := slack_nonneg t
    unfold slack at h
    linarith only [h,le_abs_self t]

lemma price_le (n : ℕ) (w : Edge → ℤ) (hz : Vanish R z) :
    price R n w ≤ energy R (candidate n w z) := by
  exact csInf_le (s := values R n w) ⟨0,lower_zero _ _ _⟩ ⟨z,hz,rfl⟩

lemma price_bound {p : ℤ}
    (h : ∀ z, Vanish R z → p ≤ energy R (candidate n w z)) : p ≤ price R n w := by
  apply le_csInf (nonempty _ _ _)
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

lemma vacant (v : Pt) : U 0 v = 0 := by
  simp [U,RotorCycles.row,RotorOdometer.stopTime,RotorDepartures.dep]

lemma vacant_flow (e : Edge) : flow 0 e = 0 := by
  simp [flow,J,stake,vacant,paid]

def canonical (R : ℤ) (n : ℕ) := stream R 0 n

lemma baseline (b : Fits R n) :
    Vanish R (canonical R n) ∧ ∀ e ∈ edges R,
      diff (canonical R n) e = flow n e - baseCurrent n e := by
  have a : Fits R 0 := ⟨b.1,by simp [vacant]⟩
  have f := connect a b
  exact ⟨f.1,fun e he => by simpa only [canonical,vacant_flow,sub_zero,Nat.cast_zero] using f.2 e he⟩

lemma canonical_energy (b : Fits R n) :
    energy R (candidate n 0 (canonical R n)) = energy R (flow n) := by
  apply sum_congr rfl
  intro e he
  have a : candidate n 0 (canonical R n) e = flow n e := by
    simp only [candidate,(baseline b).2 _ he,Pi.zero_apply]
    ring
  rw [a]

lemma diff_sub (x y : Pt → ℤ) (e : Edge) :
    diff (x-y) e = diff x e - diff y e := by
  simp only [diff,Pi.sub_apply]
  ring

theorem root_inequality (b : Fits R n) (hz : Vanish R z) {r : Pt} (hr : r ∈ faces R) :
    energy R (flow n) + 2 * (z r - canonical R n r) +
      excess R (z - canonical R n) ≤ energy R (candidate n 0 z) := by
  have v : Vanish R (z - canonical R n) := by
    intro f hf side
    simp only [Pi.sub_apply,hz _ hf side,(baseline b).1 _ hf side,sub_zero]
  have g := actual_gain (le_trans (by decide) b.1) (fits_support b) v hr
  have eq : energy R (candidate n 0 z) - energy R (flow n) =
      gain R (flow n) (z-canonical R n) := by
    unfold energy gain
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rw [diff_sub,(baseline b).2 e he,candidate,Pi.zero_apply]
    ring
  simp only [Pi.sub_apply] at g
  linarith only [eq,g]

lemma top_face (h : 2 ≤ R) : ((0,R):Pt) ∈ faces R := by simp [faces]; omega

theorem optimal (b : Fits R n) : price R n 0 = energy R (flow n) := by
  apply le_antisymm
  · exact (price_le n 0 (baseline b).1).trans_eq (canonical_energy b)
  apply price_bound
  intro z hz
  have t := top_face b.1
  have u := root_inequality b hz t
  rw [hz _ t (Or.inr (Or.inr rfl)),(baseline b).1 _ t (Or.inr (Or.inr rfl))] at u
  have := excess_nonneg R (z - canonical R n)
  omega

/-- The source stream is pointwise greatest among the minimizing streams.
All minimizing currents differ from the true one by at most a unit per edge. -/
theorem greatest (b : Fits R n) (hz : Vanish R z)
    (he : energy R (candidate n 0 z) = price R n 0) :
    (∀ r ∈ faces R, z r ≤ canonical R n r) ∧
    (∀ e ∈ edges R, |candidate n 0 z e - flow n e| ≤ 1) := by
  rw [optimal b] at he
  have all := fun {r} (hr : r ∈ faces R) => root_inequality b hz hr
  have t := top_face b.1
  have u := all t
  rw [hz _ t (Or.inr (Or.inr rfl)),(baseline b).1 _ t (Or.inr (Or.inr rfl))] at u
  have pos := excess_nonneg R (z - canonical R n)
  constructor
  · intro r hr
    have := all hr
    omega
  · intro e hm
    have lim : slack (diff (z-canonical R n) e) ≤ excess R (z-canonical R n) :=
      single_le_sum (f := fun a => slack (diff (z-canonical R n) a))
        (fun _ _ => slack_nonneg _) hm
    have eq : diff (z-canonical R n) e = candidate n 0 z e - flow n e := by
      rw [diff_sub,(baseline b).2 _ hm,candidate,Pi.zero_apply]
      ring
    rw [eq] at lim
    have s : slack (candidate n 0 z e - flow n e) ≤ 0 := by omega
    generalize candidate n 0 z e - flow n e = k at *
    unfold slack at s
    rw [← sq_abs] at s
    nlinarith [abs_nonneg k]

/-- Integrality is needed for this scalar inequality. -/
lemma scalar (d a : ℤ) : 0 ≤ slack d + 2*d*a + 2*a^2 := by
  have x := slack_nonneg (d+a)
  have y := slack_nonneg a
  have z := abs_sub (d+a) a
  rw [add_sub_cancel_right] at z
  unfold slack at *
  linarith only [x,y,z]

theorem response (b : Fits R n) (w : Edge → ℤ) :
    |price R n w - price R n 0 - linearCost R n w| ≤ quad R w := by
  rw [optimal b,abs_le]
  constructor
  · have lower : energy R (flow n) + linearCost R n w - quad R w ≤ price R n w := by
      apply price_bound
      intro z hz
      let g := z - canonical R n
      have v : Vanish R g := by
        intro f hf side
        simp only [g,Pi.sub_apply,hz _ hf side,(baseline b).1 _ hf side,sub_zero]
      have t := top_face b.1
      have a := actual_gain (le_trans (by decide) b.1) (fits_support b) v t
      rw [v _ t (Or.inr (Or.inr rfl))] at a
      have cmp : energy R (flow n) + linearCost R n w - quad R w +
          (gain R (flow n) g - excess R g) ≤ energy R (candidate n w z) := by
        simp only [energy,linearCost,quad,gain,excess,← sum_add_distrib,← sum_sub_distrib]
        apply sum_le_sum
        intro e he
        have q : candidate n w z e = flow n e + diff g e + w e := by
          unfold g
          rw [candidate,diff_sub,(baseline b).2 _ he]
          ring
        rw [q]
        linarith only [scalar (diff g e) (w e)]
      linarith only [a,cmp]
    omega
  · have eq : energy R (candidate n w (canonical R n)) =
        energy R (flow n) + linearCost R n w + quad R w := by
      simp only [energy,linearCost,quad,← sum_add_distrib]
      apply sum_congr rfl
      intro e he
      rw [candidate,(baseline b).2 e he]
      ring
    have := price_le n w (baseline b).1
    omega

end RotorDual
end

/-!
Response at every floor edge, with one universal additive constant.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ}

def probe (m : ℤ) (e : Edge) : ℤ := if e = (true,m-1,0) then 1 else 0
def slope (R : ℤ) (n : ℕ) (m : ℤ) := price R n (probe m) - price R n 0

theorem floor_response (b : Fits R n) (m : ℤ) (lo : 1-R ≤ m) (hi : m ≤ R) :
    |slope R n m - 2 * (c n m:ℤ)| ≤ 1 := by
  have mE : (true,m-1,(0:ℤ)) ∈ edges R := by
    have := b.1
    simp [edges,hedges,vedges]
    omega
  have lin : linearCost R n (probe m) = 2 * (c n m:ℤ) := by
    simp [linearCost,probe,mul_ite,mE,floor_flow,bias]
  have q : quad R (probe m) = 1 := by
    simp [quad,probe,ite_pow,mE]
  have e := response b (probe m)
  rw [lin,q] at e
  exact e

theorem simultaneous (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, ∀ m : ℤ, 1-R ≤ m → m ≤ R →
    |slope R n m - 2 * (c n m:ℤ)| ≤ 1 := by
  obtain ⟨K,h⟩ := large n
  exact ⟨K,fun R hr => floor_response (h R hr)⟩

/-- The original target, separately for each fixed m. The minimum is
over a finite rectangle of integer arrays with three zero sides. -/
theorem response_iff (m : ℤ) :
    (∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ)-n*q m| ≤ B) ↔
    (∃ D : ℝ, ∀ n : ℕ, ∃ K : ℤ, ∀ R ≥ K, |(slope R n m:ℝ)-2*n*q m| ≤ D) := by
  have approx (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, |(slope R n m:ℝ)-2*(c n m:ℝ)| ≤ 1 := by
    obtain ⟨K,h⟩ := simultaneous n
    refine ⟨max K (|m|+1),fun R hr => ?_⟩
    obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
    have x := le_abs_self m
    have y := neg_le_abs m
    exact_mod_cast h R hr1 m (by omega) (by omega)
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2*B+1,fun n => ?_⟩
    obtain ⟨K,hK⟩ := approx n
    refine ⟨K,fun R hr => ?_⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h n),abs_le.mp (hK R hr)]
  · rintro ⟨D,h⟩
    refine ⟨(D+1)/2,fun n => ?_⟩
    obtain ⟨K,hK⟩ := approx n
    obtain ⟨L,hL⟩ := h n
    have a := hK (max K L) (le_max_left _ _)
    have b := hL (max K L) (le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

/-- No limits or harmonic measure enter the remaining doubled-slope test. -/
theorem doubling_iff (m : ℤ) :
    (∃ B : ℕ, ∀ n : ℕ, |(c (2*n) m:ℤ)-2*c n m| ≤ B) ↔
    (∃ D : ℕ, ∀ n : ℕ, ∃ K : ℤ, ∀ R ≥ K, |slope R (2*n) m-2*slope R n m| ≤ D) := by
  have eq (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K,
      |(slope R (2*n) m-2*slope R n m)-2*((c (2*n) m:ℤ)-2*c n m)| ≤ 3 := by
    obtain ⟨K,h⟩ := simultaneous n
    obtain ⟨L,g⟩ := simultaneous (2*n)
    refine ⟨max (max K L) (|m|+1),fun R hr => ?_⟩
    obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
    obtain ⟨hr3,hr4⟩ := max_le_iff.mp hr1
    have x := le_abs_self m
    have y := neg_le_abs m
    have a := h R hr3 m (by omega) (by omega)
    have b := g R hr4 m (by omega) (by omega)
    rw [abs_le] at a b ⊢
    omega
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2*B+3,fun n => ?_⟩
    obtain ⟨K,hK⟩ := eq n
    refine ⟨K,fun R hr => ?_⟩
    have a := abs_le.mp (h n)
    have b := abs_le.mp (hK R hr)
    rw [abs_le]
    omega
  · rintro ⟨D,h⟩
    refine ⟨(D+3)/2,fun n => ?_⟩
    obtain ⟨K,hK⟩ := eq n
    obtain ⟨L,hL⟩ := h n
    have a := abs_le.mp (hK (max K L) (le_max_left _ _))
    have b := abs_le.mp (hL (max K L) (le_max_right _ _))
    rw [abs_le]
    omega

end RotorDual
end

/-!
An intrinsic static problem, with no prescribed radius. The admissible
variables are compact integer currents on the upper half-lattice.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

def SmallEdge (K : Edge → ℤ) :=
  ∃ S : Finset Edge, ∀ e, K e ≠ 0 → e ∈ S ∧ 0 ≤ e.2.2

def Feasible (n : ℕ) (K : Edge → ℤ) : Prop :=
  SmallEdge K ∧ ∀ x y : ℤ, 0 ≤ y →
    K (false,x+1,y) - K (false,x,y) + K (true,x,y) - K (true,x,y+1) =
    if x = -1 ∧ y = 0 then (n:ℤ) else 0

def totalCost (K : Edge → ℤ) : ℤ := ∑ᶠ e : Edge, (K e ^ 2 - bias e * K e)
def costs (n : ℕ) (w : Edge → ℤ) := {p : ℤ | ∃ K, Feasible n K ∧ totalCost (K+w) = p}
def minimumCost (n : ℕ) (w : Edge → ℤ) : ℤ := sInf (costs n w)

variable {n : ℕ} {R : ℤ} {K w : Edge → ℤ}

lemma feasible (n : ℕ) : Feasible n (flow n) := by
  obtain ⟨B,hB⟩ := large n
  constructor
  · refine ⟨edges B, fun e he => ?_⟩
    have a : e ∈ edges B := by
      by_contra hm
      exact he (outside (fits_support (hB B le_rfl)) hm)
    exact ⟨a,(mem_Icc.mp (mem_product.mp (ends a).1).2).1⟩
  · intro x y hy
    rw [divergence_shift _ _ _ hy]
    simp [baseCurrent,direct]

lemma box_edge (hk : SmallEdge K) : ∃ B : ℤ, ∀ R ≥ B, ∀ e, e ∉ edges R → K e = 0 := by
  obtain ⟨S,hS⟩ := hk
  let size (e : Edge) := |e.2.1| + e.2.2 + 2
  obtain ⟨f,_,maximal⟩ := exists_max_image (insert direct S) size ⟨_,mem_insert_self _ _⟩
  refine ⟨size f,fun R hR e he => ?_⟩
  by_contra h
  obtain ⟨m,ny⟩ := hS e h
  have le := (maximal e (mem_insert_of_mem m)).trans hR
  apply he
  rcases e with ⟨b,x,y⟩
  have a := le_abs_self x
  have c := neg_le_abs x
  cases b <;> simp [size,edges,hedges,vedges] at le ny ⊢ <;> omega

lemma total_cost_eq (h : ∀ e, e ∉ edges R → K e = 0) : totalCost K = energy R K := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra no
  exact he (by simp [h e no])

lemma closed_feasible (hk : Feasible n K) (hR : 1 ≤ R)
    (off : ∀ e, e ∉ edges (R-1) → K e = 0) :
    Closed R (fun e => K e - baseCurrent n e) := by
  constructor
  · intro x y hy
    have a := hk.2 x y hy
    simp [baseCurrent,direct,show y+1 ≠ 0 by omega] at *
    omega
  · constructor
    · intro x
      have no : (true,x,R) ∉ edges (R-1) := by simp [edges,hedges,vedges]
      simp [off _ no,baseCurrent,direct,show R ≠ 0 by omega]
    · intro x y he
      have no : (false,x,y) ∉ edges (R-1) := by simp [edges,hedges,vedges]; omega
      simp [off _ no,baseCurrent,direct]

lemma competitor (hk : Feasible n K) (hw : SmallEdge w) :
    ∃ B : ℤ, ∀ R ≥ B, price R n w ≤ totalCost (K+w) := by
  obtain ⟨A,ha⟩ := box_edge hk.1
  obtain ⟨C,hc⟩ := box_edge hw
  refine ⟨max 1 (max (A+1) C),fun R hR => ?_⟩
  obtain ⟨r,ac⟩ := max_le_iff.mp hR
  obtain ⟨a,c⟩ := max_le_iff.mp ac
  have cl := closed_feasible hk r (ha (R-1) (by omega))
  have off : ∀ e, e ∉ edges R → (K+w) e = 0 := by
    intro e he
    simp only [Pi.add_apply,ha R (by omega) e he,hc R c e he,zero_add]
  rw [total_cost_eq off]
  apply (price_le n w (vanish_sheet cl)).trans_eq
  apply sum_congr rfl
  intro e he
  have eq : candidate n w (sheet R (fun e => K e - baseCurrent n e)) e = (K+w) e := by
    rw [candidate,integrating cl e he,Pi.add_apply]
    ring
  rw [eq]

end RotorDual
end

noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

def chargeAll (n : ℕ) (w : Edge → ℤ) :=
  ∑ᶠ e : Edge, (2 * flow n e - bias e)*w e
def normAll (w : Edge → ℤ) := ∑ᶠ e : Edge, (w e ^ 2)

variable {n : ℕ} {R : ℤ} {K w : Edge → ℤ}

lemma charge_eq (n : ℕ) (h : ∀ e, e ∉ edges R → w e = 0) :
    chargeAll n w = linearCost R n w := by
  apply finsum_eq_sum_of_support_subset
  intro e hm
  by_contra no
  exact hm (by simp [h e no])

lemma norm_eq (h : ∀ e, e ∉ edges R → w e = 0) : normAll w = quad R w := by
  apply finsum_eq_sum_of_support_subset
  intro e hm
  by_contra no
  exact hm (by simp [h e no])

lemma competitor_lower (hk : Feasible n K) (hw : SmallEdge w) :
    E n + chargeAll n w - normAll w ≤ totalCost (K+w) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := competitor hk hw
  obtain ⟨f,hf⟩ := box_edge hw
  let R := max (max b d) f
  have h : max b d ≤ R := le_max_left _ _
  have a := hb R ((le_max_left _ _).trans h)
  have c := hd R ((le_max_right _ _).trans h)
  have v := hf R (le_max_right _ _)
  rw [total a,charge_eq n v,norm_eq v]
  have t := (abs_le.mp (response a w)).1
  rw [optimal a] at t
  omega

lemma competitor_upper (n : ℕ) (hw : SmallEdge w) :
    totalCost (flow n+w) = E n + chargeAll n w + normAll w := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨f,hf⟩ := box_edge hw
  let R := max b f
  have a := hb R (le_max_left _ _)
  have c := hf R (le_max_right _ _)
  have off : ∀ e, e ∉ edges R → (flow n+w) e = 0 := by
    intro e he
    have z : flow n e = 0 := outside (fits_support a) he
    simp [z,c e he]
  rw [total_cost_eq off,total a,charge_eq n c,norm_eq c]
  simp only [energy,linearCost,quad,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Pi.add_apply]
  ring

lemma attainable (n : ℕ) (hw : SmallEdge w) : minimumCost n w ∈ costs n w := by
  have lo : BddBelow (costs n w) := by
    refine ⟨E n + chargeAll n w - normAll w,?_⟩
    rintro _ ⟨K,hk,rfl⟩
    exact competitor_lower hk hw
  exact Int.csInf_mem ⟨_,flow n,feasible n,rfl⟩ lo

theorem response_all (n : ℕ) (hw : SmallEdge w) :
    |minimumCost n w - E n - chargeAll n w| ≤ normAll w := by
  have lo : E n + chargeAll n w - normAll w ∈ lowerBounds (costs n w) := by
    rintro _ ⟨K,hk,rfl⟩
    exact competitor_lower hk hw
  have up : minimumCost n w ≤ totalCost (flow n+w) :=
    csInf_le (s := costs n w) ⟨_,lo⟩ ⟨flow n,feasible n,rfl⟩
  rw [competitor_upper n hw] at up
  have le := lo (attainable n hw)
  rw [abs_le]
  omega

theorem minimum_eq (n : ℕ) : minimumCost n 0 = E n := by
  have h := response_all n (w := 0) ⟨∅,by simp⟩
  simpa [chargeAll,normAll,sub_eq_zero] using h

def marginal (n : ℕ) (m : ℤ) := minimumCost n (probe m) - minimumCost n 0

lemma small_probe (m : ℤ) : SmallEdge (probe m) := by
  refine ⟨{(true,m-1,0)},fun e he => ?_⟩
  have eq : e = (true,m-1,0) := by by_contra no; simp [probe,no] at he
  subst e
  simp

theorem all_sites (n : ℕ) (m : ℤ) :
    |marginal n m - 2*(c n m:ℤ)| ≤ 1 := by
  have h := response_all n (small_probe m)
  obtain ⟨B,hB⟩ := box_edge (small_probe m)
  let R := max B (|m|+1)
  have v := hB R (le_max_left _ _)
  have hR : |m|+1 ≤ R := le_max_right _ _
  have mE : (true,m-1,(0:ℤ)) ∈ edges R := by
    have x := le_abs_self m
    have y := neg_le_abs m
    simp [edges,hedges,vedges]
    omega
  have l : linearCost R n (probe m) = 2 * (c n m:ℤ) := by
    simp [linearCost,probe,mul_ite,mE,floor_flow,bias]
  have q : quad R (probe m) = 1 := by
    simp [quad,probe,ite_pow,mE]
  rw [charge_eq n v,norm_eq v,l,q] at h
  rw [marginal,minimum_eq]
  exact h

end RotorDual
end
end

-- === Matching ===

/-!
A compact binary representative of the curl of the actual current.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
Uses the last-exit argument of @kamn (see Dual.lean) and the
free-edge cut argument in Weight.lean. Unlike a comparison for a given
weight function, this constructs one choice working for every weight.
-/
noncomputable section
namespace RotorDual
open Finset Compass
variable {R : ℤ} {d : Pt → Compass} {rank : Pt → ℤ}

def Binary (t : Edge → ℤ) := ∀ e, t e = 0 ∨ t e = 1
def bill (t : Edge → ℤ) (ψ : Pt → ℤ) (e : Edge) := ψ e.2 + t e * diff ψ e

private lemma pay {s : Finset Pt} {e : Edge} (h : boundary s e) :
    ∃ f ∈ s, ¬ touching (s.erase f) e ∧
      ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ ∀ ψ : Pt → ℤ, ψ e.2 + b*diff ψ e = ψ f := by
  by_cases a : e.2 ∈ s
  · have b : edgeTip e ∉ s := fun b => h (iff_of_true a b)
    refine ⟨e.2,a,?_,0,Or.inl rfl,by simp⟩
    rintro (m|m)
    · exact (mem_erase.mp m).1 rfl
    · exact b (mem_erase.mp m).2
  · have b : edgeTip e ∈ s := by by_contra b; exact h (iff_of_false a b)
    refine ⟨edgeTip e,b,?_,1,Or.inr rfl,by intro ψ; simp [diff]⟩
    rintro (m|m)
    · exact a (mem_erase.mp m).2
    · exact (mem_erase.mp m).1 rfl

/-- Matching a free incident edge to each nonroot face, simultaneously. -/
private theorem assign {r : Pt} (grow : Ranked R d rank) (hr : r ∈ faces R)
    (s : Finset Pt) (valid : s ⊆ faces R) (miss : r ∉ s) :
    ∃ A ⊆ free R d, A.card = s.card ∧ (∀ e ∈ A, touching s e) ∧
    ∃ t : Edge → ℤ, Binary t ∧ ∀ ψ : Pt → ℤ, ∑ e ∈ A, bill t ψ e = ∑ f ∈ s, ψ f := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨e,he,bd⟩ := free_crossing grow valid hr miss hs
      obtain ⟨f,hf,no,b,hb,cost⟩ := pay bd
      have sub := erase_subset f s
      obtain ⟨A,ha,card,touch,t,ht,eq⟩ := ih (s.erase f) (erase_ssubset hf)
        (sub.trans valid) (fun z => miss (sub z))
      have ne : e ∉ A := fun h => no (touch e h)
      let u (a : Edge) := if a=e then b else t a
      refine ⟨insert e A,insert_subset he ha,?_,?_,u,?_,?_⟩
      · rw [card_insert_of_notMem ne,card,card_erase_add_one hf]
      · intro g hg
        rcases mem_insert.mp hg with rfl|m
        · by_contra bad
          simp only [touching,not_or] at bad
          exact bd (iff_of_false bad.1 bad.2)
        · exact (touch g m).imp (fun x => sub x) (fun x => sub x)
      · intro a; unfold u; split
        · exact hb
        · exact ht a
      · intro ψ
        have same : ∑ a ∈ A, bill u ψ a = ∑ a ∈ A, bill t ψ a := by
          apply sum_congr rfl
          intro a ma
          have neq : a ≠ e := fun h => ne (h ▸ ma)
          simp [bill,u,neq]
        have first : bill u ψ e = ψ f := by simpa only [bill,u,if_true] using cost ψ
        rw [sum_insert ne,same,eq,first,add_sum_erase _ _ hf]
    · refine ⟨∅,empty_subset _,?_,by simp,fun _ => 0,fun _ => Or.inl rfl,?_⟩ <;>
        simp [not_nonempty_iff_eq_empty.mp hs]

/-- Each selected last exit is assigned its marker. -/
theorem allocation (hR : 1 ≤ R) (grow : Ranked R d rank)
    {mark : Pt → Pt} (adj : ∀ v, mark v = (chosen d v).2 ∨ mark v = edgeTip (chosen d v))
    {r : Pt} (hr : r ∈ faces R) :
    ∃ t : Edge → ℤ, Binary t ∧ ∀ ψ : Pt → ℤ,
      ∑ e ∈ edges R, bill t ψ e =
      (∑ v ∈ verts R, ψ (mark v)) + ∑ f ∈ (faces R).erase r, ψ f := by
  classical
  let sel := (verts R).image (chosen d)
  have sub : sel ⊆ edges R := by
    intro e h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact incident_mem hv _
  have sc : sel.card = (verts R).card := card_image_of_injOn (chosen_inj grow)
  obtain ⟨A,ha,ca,_,u,hu,eq⟩ := assign grow hr _ (erase_subset r _) (notMem_erase _ _)
  have ae : A = free R d := by
    apply eq_of_subset_of_card_le ha
    change (edges R \ sel).card ≤ A.card
    rw [card_sdiff_of_subset sub,sc,ca,card_erase_of_mem hr]
    have := counts hR
    omega
  rw [ae] at eq
  let markBase (e : Edge) := ∃ v ∈ verts R, chosen d v = e ∧ mark v = e.2
  let t (e : Edge) := if e ∈ sel then (if markBase e then (0:ℤ) else 1) else u e
  refine ⟨t,?_,fun ψ => ?_⟩
  · intro e; unfold t; split
    · split <;> simp
    · exact hu e
  have a : (∑ e ∈ sel, bill t ψ e) = ∑ v ∈ verts R, ψ (mark v) := by
    unfold sel
    rw [sum_image (chosen_inj grow)]
    apply sum_congr rfl
    intro v hv
    have hi : chosen d v ∈ sel := mem_image_of_mem _ hv
    simp only [bill,t,if_pos hi]
    by_cases h : markBase (chosen d v)
    · obtain ⟨w,hw,ew,em⟩ := h
      have e := chosen_inj grow hw hv ew
      subst w
      rw [if_pos (show markBase (chosen d v) from ⟨v,hv,rfl,em⟩),zero_mul,add_zero,em]
    · have e := (adj v).resolve_left (fun e => h ⟨v,hv,rfl,e⟩)
      rw [if_neg h,one_mul,e,diff]
      ring
  have b : ∑ e ∈ free R d, bill t ψ e = ∑ f ∈ (faces R).erase r, ψ f := by
    rw [← eq ψ]
    apply sum_congr rfl
    intro e he
    have n : e ∉ sel := (mem_sdiff.mp he).2
    simp [bill,t,n]
  have all : (∑ e ∈ free R d, bill t ψ e) + (∑ e ∈ sel, bill t ψ e) =
      ∑ e ∈ edges R, bill t ψ e := sum_sdiff sub
  rw [← all,a,b,add_comm]

/-- With the northeast root, the all-west last exits assign every edge
to its base. This identity includes the outer three sides. -/
theorem base_count (R : ℤ) (ψ : Pt → ℤ) :
    ∑ e ∈ edges R, ψ e.2 =
    (∑ v ∈ verts R, ψ (sw v)) + ∑ f ∈ (faces R).erase (R,R), ψ f := by
  let a := (faces R).filter (fun v => v.1 < R)
  let b := (faces R).filter (fun v => v.2 < R)
  have ah : hedges R = {true} ×ˢ a := by
    ext ⟨q,x,y⟩
    simp [hedges,a,faces]
    omega
  have bv : vedges R = {false} ×ˢ b := by
    ext ⟨q,x,y⟩
    simp [vedges,b,faces]
    omega
  have ab : (verts R).image sw = a ∩ b := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨i,j⟩,m,e⟩ := mem_image.mp h
      simp [sw,verts,a,b,faces] at m e ⊢
      omega
    · intro h
      refine mem_image.mpr ⟨(x+1,y+1),?_,by simp [sw]⟩
      simp [verts,a,b,faces] at h ⊢
      omega
  have uni : a ∪ b = (faces R).erase (R,R) := by
    ext ⟨x,y⟩
    simp [a,b,faces]
    omega
  have inj : Set.InjOn sw (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    simpa [sw] using h
  rw [edges,sum_union (disjoint_hv R),ah,bv,← sum_image inj,ab,← uni]
  simp only [sum_product,sum_singleton]
  rw [add_comm (∑ x ∈ a ∩ b, ψ x),sum_union_inter]

theorem representative (n : ℕ) (R : ℤ) (hR : 1 ≤ R) (hu : Supported R (U n)) :
    ∃ t : Edge → ℤ, Binary t ∧ ∀ ψ : Pt → ℤ,
    ∑ e ∈ edges R, (flow n e - t e)*diff ψ e = 0 := by
  have hr : (R,R) ∈ faces R := by simp [faces]; omega
  obtain ⟨t,ht,he⟩ := allocation hR (ordered n R)
    (mark := fun v => faceMark true (U n v) v) (fun v => marker_adjacent true (U n v) v) hr
  refine ⟨t,ht,fun ψ => ?_⟩
  have m := he ψ
  simp only [bill,sum_add_distrib,base_count] at m
  simp only [flow,sub_mul,sum_sub_distrib,curl hu]
  linarith only [m]

end RotorDual
end

-- === Primitive ===

/-!
A compact primitive of the zero-curl current, including the outer faces.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset

def primitive (K : Edge → ℤ) (p : Pt) :=
  ∑ y ∈ Ico (0:ℤ) p.2, K (true,p.1-1,y)
def grad (u : Pt → ℤ) (e : Edge) : ℤ :=
  if e.1 then u (e.2.1+1,e.2.2+1) - u (e.2.1+1,e.2.2)
  else u (e.2.1,e.2.2+1) - u (e.2.1+1,e.2.2+1)
def pin (x y : ℤ) (p : Pt) : ℤ := if p = (x,y) then 1 else 0

def Off (R : ℤ) (K : Edge → ℤ) := ∀ e, e ∉ edges R → K e = 0
def ClosedCurl (R : ℤ) (K : Edge → ℤ) :=
  ∀ ψ : Pt → ℤ, ∑ e ∈ edges R, K e * diff ψ e = 0

variable {R : ℤ} {K : Edge → ℤ}

theorem local_eq (off : Off R K) (h : ClosedCurl R K) (x y : ℤ) :
    K (true,x-1,y) + K (false,x,y-1) - K (true,x,y) - K (false,x,y) = 0 := by
  let f (a : Edge) (e : Edge) := if e=a then K a else 0
  have sing (a : Edge) : ∑ e ∈ edges R, f a e = K a := by
    by_cases m : a ∈ edges R
    · simp [f,m]
    · simp [f,off _ m]
  have atom (a e : Edge) : f a e = if e=a then K e else 0 := by
    by_cases t : e=a <;> simp [f,t]
  have eq (e : Edge) : K e * diff (pin x y) e =
      f (true,x-1,y) e + f (false,x,y-1) e - f (true,x,y) e - f (false,x,y) e := by
    simp only [atom]
    rcases e with ⟨b,i,j⟩
    have a : i+1=x ↔ i=x-1 := by omega
    have c : j+1=y ↔ j=y-1 := by omega
    cases b <;> simp [diff,pin,edgeTip,a,c,mul_sub,mul_ite]
  have u := h (pin x y)
  simp only [eq,sum_add_distrib,sum_sub_distrib,sing] at u
  exact u

lemma primitive_incr (K : Edge → ℤ) (x y : ℤ) (h : 0 ≤ y) :
    primitive K (x,y+1) = primitive K (x,y) + K (true,x-1,y) := by
  have ins : Ico 0 (y+1) = insert y (Ico 0 y) := by
    ext a; simp only [mem_insert,mem_Ico]; omega
  simp only [primitive,ins,sum_insert (by simp : y ∉ Ico 0 y)]
  rw [add_comm]

lemma primitive_low (K : Edge → ℤ) (x y : ℤ) (h : y ≤ 0) :
    primitive K (x,y) = 0 := by simp [primitive,Ico_eq_empty_of_le h]

lemma primitive_row (off : Off R K) (h : ClosedCurl R K) (x y : ℤ) (hy : 0 ≤ y) :
    primitive K (x,y) - primitive K (x+1,y) = K (false,x,y-1) := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hy
  induction k with
  | zero =>
    have e : K (false,x,-1) = 0 := off _ (by simp [edges,hedges,vedges])
    simp [primitive,e]
  | succ k ih =>
    rw [Nat.cast_succ,primitive_incr _ _ _ (by omega),primitive_incr _ _ _ (by omega),
      add_sub_cancel_right,add_sub_cancel_right]
    have := local_eq off h x k
    omega

theorem primitive_grad (off : Off R K) (h : ClosedCurl R K) (e : Edge) :
    grad (primitive K) e = K e := by
  rcases e with ⟨b,x,y⟩
  by_cases hy : 0 ≤ y
  · cases b
    · simpa [grad] using primitive_row off h x (y+1) (by omega)
    · simp [grad,primitive_incr _ _ _ hy]
  · have z := off (b,x,y) (by cases b <;> simp [edges,hedges,vedges,hy])
    simp [grad,primitive_low _ _ y (by omega),primitive_low _ _ (y+1) (by omega),z]

lemma side_zero (off : Off R K) (x y : ℤ) (hx : x < 1-R ∨ R < x) :
    primitive K (x,y) = 0 := by
  apply sum_eq_zero
  intro i _
  apply off
  simp [edges,hedges,vedges]
  omega

theorem primitive_off (off : Off R K) (h : ClosedCurl R K) (p : Pt) (hp : p ∉ verts R) :
    primitive K p = 0 := by
  rcases p with ⟨x,y⟩
  by_cases hx : x < 1-R ∨ R < x
  · exact side_zero off x y hx
  by_cases hy : y ≤ 0
  · exact primitive_low _ x y hy
  have high : R < y := by simp [verts] at hp; omega
  refine down_induction (P := fun i => primitive K (i,y) = 0) (show x ≤ R+1 by omega)
    (side_zero off _ _ (by omega)) ?_
  intro i _ _ ih
  have z := off (false,i,y-1) (by simp [edges,hedges,vedges]; omega)
  have t := primitive_row off h i y (by omega)
  omega

def InBox (R : ℤ) (u : Pt → ℤ) := ∀ p, p ∉ verts R → u p = 0
def Calibrates (K : Edge → ℤ) (u : Pt → ℤ) :=
  ∀ e, K e = grad u e ∨ K e = grad u e + 1

/-- A compact exact binary calibration, all edges at once, including the
unvisited part of the original half-plane. -/
theorem calibration {n : ℕ} (b : Fits R n) :
    ∃ u : Pt → ℤ, InBox R u ∧ Calibrates (flow n) u := by
  obtain ⟨t,ht,he⟩ := representative n R (le_trans (by decide) b.1) (fits_support b)
  let K (e : Edge) := if e ∈ edges R then flow n e - t e else 0
  have off : Off R K := fun _ h => if_neg h
  have curl : ClosedCurl R K := by
    intro ψ
    rw [← he ψ]
    refine sum_congr rfl (fun e he => ?_)
    rw [show K e = flow n e - t e from if_pos he]
  refine ⟨primitive K,primitive_off off curl,fun e => ?_⟩
  rw [primitive_grad off curl]
  by_cases m : e ∈ edges R
  · have a := ht e
    simp only [K,if_pos m]
    omega
  · have z : flow n e = 0 := outside (fits_support b) m
    exact Or.inl (z.trans (off e m).symm)

end RotorDual
end

-- === Scalar ===

/-!
Exact compact integer Dirichlet principle for the south-first walk.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
Ho2ru's parent board notes 2743439 and 2743559 introduce the two
variational problems. We give an exact equality and simultaneous
complementary slackness with the actual net current.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {u : Pt → ℤ} {n : ℕ}

def Compact (u : Pt → ℤ) := ∃ R : ℤ, InBox R u
def dirichlet (u : Pt → ℤ) : ℤ := ∑ᶠ e : Edge, grad u e ^ 2
def objective (n : ℕ) (u : Pt → ℤ) : ℤ := 2*n*u (0,1) - dirichlet u
def best (n : ℕ) (u : Pt → ℤ) : Prop :=
  Compact u ∧ ∀ v : Pt → ℤ, Compact v → objective n v ≤ objective n u

lemma in_larger {S : ℤ} (a : InBox R u) (h : R ≤ S) : InBox S u := by
  intro p hp
  apply a
  simp only [verts,mem_product,mem_Icc] at hp ⊢
  omega

private def vertexTerm (K : Edge → ℤ) (u : Pt → ℤ) (d : Compass) (e : Edge) :=
  if e.1 = along d then K e * u (org e d) else 0

private lemma from_vertex (hu : InBox R u) (K : Edge → ℤ) (d : Compass) :
    ∑ e ∈ edges R, vertexTerm K u d e =
    ∑ v ∈ verts R, K (incident v d)*u v := by
  rw [reindex R d]
  · apply sum_congr rfl
    rintro ⟨x,y⟩ _
    cases d <;> simp [vertexTerm,incident,along,org,sw,se,nw]
  · intro e _ h
    simp [vertexTerm,h]
  · intro e _ _ h
    simp [vertexTerm,hu _ h]

theorem by_parts (hu : InBox R u) (K : Edge → ℤ) :
    ∑ e ∈ edges R, K e * grad u e =
    ∑ v ∈ verts R, (K (incident v east) - K (incident v west) +
      K (incident v south) - K (incident v north))*u v := by
  have eq (e : Edge) : K e * grad u e =
      vertexTerm K u east e - vertexTerm K u west e +
      vertexTerm K u south e - vertexTerm K u north e := by
    rcases e with ⟨b,x,y⟩
    cases b <;> simp [grad,vertexTerm,org,along,mul_sub]
  simp only [eq,sum_sub_distrib,sum_add_distrib,from_vertex hu,sub_mul,add_mul]

theorem grad_zero (hu : InBox R u) : ∑ e ∈ edges R, grad u e = 0 := by
  simpa using by_parts hu (fun _ => 1)

theorem flux_pair (hR : 1 ≤ R) (hu : InBox R u) (n : ℕ) :
    ∑ e ∈ edges R, flow n e * grad u e = (n:ℤ)*u (0,1) := by
  rw [by_parts hu]
  have m : ((0,1):Pt) ∈ verts R := by simp [verts]; omega
  have eq (v : Pt) (hv : v ∈ verts R) :
      (flow n (incident v east) - flow n (incident v west) +
        flow n (incident v south) - flow n (incident v north))*u v =
      if v=(0,1) then (n:ℤ)*u (0,1) else 0 := by
    rcases v with ⟨x,y⟩
    have hy : 1 ≤ y := (mem_Icc.mp (mem_product.mp hv).2).1
    simp only [incident,se,sw,nw,divergence n x y hy,RotorCycles.injection]
    split <;> simp_all only [zero_mul,Prod.mk.injEq]
  rw [sum_congr rfl eq]
  simp [m]

lemma grad_outside (hu : InBox R u) {e : Edge} (he : e ∉ edges R) :
    grad u e = 0 := by
  have zero (d : Compass) (h : e.1 = along d) : u (org e d) = 0 := by
    apply hu
    intro m
    apply he
    have id : incident (org e d) d = e := by
      rcases e with ⟨b,x,y⟩
      cases d <;> simp [along,incident,org,sw,se,nw] at h ⊢ <;> simp [h]
    exact id ▸ incident_mem m d
  rcases e with ⟨b,x,y⟩
  cases b
  · exact sub_eq_zero.mpr ((zero east rfl).trans (zero west rfl).symm)
  · exact sub_eq_zero.mpr ((zero south rfl).trans (zero north rfl).symm)

theorem dirichlet_eq (hu : InBox R u) :
    dirichlet u = ∑ e ∈ edges R, grad u e^2 := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra no
  exact he (by simp [grad_outside hu no])

def truncatedHeight (R : ℤ) (p : Pt) : ℤ := if p ∈ verts R then p.2 else 0

theorem vertical (b : Fits R n) :
    ∑ e ∈ edges R, flow n e * (1 - bias e) = n := by
  have hR := b.1
  have h : InBox R (truncatedHeight R) := fun p hp => if_neg hp
  have q : truncatedHeight R (0,1) = 1 := by
    rw [truncatedHeight,if_pos (by simp [verts]; omega)]
  calc
    _ = ∑ e ∈ edges R, flow n e * grad (truncatedHeight R) e := by
      apply sum_congr rfl
      rintro ⟨a,x,y⟩ he
      cases a
      · by_cases s : x = -R ∨ x = R
        · simp [side_flow b x y s]
        simp [edges,hedges,vedges] at he
        have le : (x,y+1) ∈ verts R := by simp [verts]; omega
        have ri : (x+1,y+1) ∈ verts R := by simp [verts]; omega
        simp [bias,grad,truncatedHeight,le,ri]
      · by_cases s : y = R
        · subst y; simp [top_flow b]
        simp [edges,hedges,vedges] at he
        have top : (x+1,y+1) ∈ verts R := by simp [verts]; omega
        have bot : truncatedHeight R (x+1,y) = y := by
          by_cases z : y=0
          · simp [z,truncatedHeight]
          exact if_pos (by simp [verts]; omega)
        simp only [bias,grad,if_true,bot]
        rw [truncatedHeight,if_pos top]
        simp
    _ = _ := by rw [flux_pair (by omega) h,q,mul_one]

def loss (n : ℕ) (u : Pt → ℤ) (e : Edge) : ℤ :=
  (flow n e - grad u e)^2 - (flow n e - grad u e)

lemma loss_nonneg (n : ℕ) (u : Pt → ℤ) (e : Edge) : 0 ≤ loss n u e := by
  have h := slack_nonneg (flow n e - grad u e)
  unfold loss slack at *
  linarith only [h,le_abs_self (flow n e - grad u e)]

theorem cost_split (b : Fits R n) (hu : InBox R u) :
    E n = (n:ℤ) + objective n u + ∑ e ∈ edges R, loss n u e := by
  have a := flux_pair (le_trans (by decide) b.1) hu n
  have t := vertical b
  have g := grad_zero hu
  have eq : E n = (∑ e ∈ edges R, flow n e * (1 - bias e)) +
      (2*(∑ e ∈ edges R, flow n e * grad u e) - dirichlet u)
      - (∑ e ∈ edges R, grad u e) + ∑ e ∈ edges R, loss n u e := by
    rw [total b,dirichlet_eq hu]
    simp only [energy,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    unfold loss
    ring
  rw [eq,t,a,g,sub_zero,objective]
  ring

end RotorDual
end

-- === Optimal ===

/-!
Complementary slackness, one-sided readout and sign constraints on A402155.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

variable {n : ℕ} {u : Pt → ℤ}

lemma common (n : ℕ) (hu : Compact u) : ∃ R : ℤ, Fits R n ∧ InBox R u := by
  obtain ⟨S,hS⟩ := hu
  obtain ⟨T,hT⟩ := large n
  exact ⟨max S T,hT _ (le_max_right _ _),in_larger hS (le_max_left _ _)⟩

theorem weak (n : ℕ) (hu : Compact u) : objective n u ≤ E n - n := by
  obtain ⟨R,b,h⟩ := common n hu
  rw [cost_split b h]
  have a := sum_nonneg (s := edges R) (fun e _ => loss_nonneg n u e)
  omega

lemma vanishing_iff (n : ℕ) (u : Pt → ℤ) (e : Edge) :
    loss n u e = 0 ↔ flow n e = grad u e ∨ flow n e = grad u e + 1 := by
  rw [loss,pow_two,← mul_sub_one,mul_eq_zero]
  omega

theorem tight (hu : Compact u) :
    objective n u = E n - n ↔ Calibrates (flow n) u := by
  obtain ⟨R,b,h⟩ := common n hu
  have z := cost_split b h
  constructor
  · intro he e
    by_cases he' : e ∈ edges R
    · have a : loss n u e ≤ ∑ f ∈ edges R, loss n u f :=
        single_le_sum (f := loss n u) (fun _ _ => loss_nonneg _ _ _) he'
      exact (vanishing_iff _ _ _).mp (le_antisymm (by omega) (loss_nonneg _ _ _))
    · have a : flow n e = 0 := outside (fits_support b) he'
      exact Or.inl (a.trans (grad_outside h he').symm)
  · intro hc
    have a : ∑ e ∈ edges R, loss n u e = 0 :=
      sum_eq_zero (fun e _ => (vanishing_iff _ _ _).mpr (hc e))
    omega

/-- Full compact primal-dual equality. No predetermined box occurs here. -/
theorem strong (n : ℕ) :
    IsGreatest {p : ℤ | ∃ u : Pt → ℤ, Compact u ∧ objective n u = p} (E n - n) := by
  constructor
  · obtain ⟨R,h⟩ := large n
    obtain ⟨u,hu,cal⟩ := calibration (h R le_rfl)
    exact ⟨u,⟨R,hu⟩,(tight ⟨R,hu⟩).mpr cal⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact weak n hv

theorem best_iff : best n u ↔ Compact u ∧ Calibrates (flow n) u := by
  constructor
  · rintro ⟨hu,h⟩
    obtain ⟨v,hv,hv'⟩ := (strong n).1
    exact ⟨hu,(tight hu).mp (le_antisymm (weak n hu) (hv' ▸ h v hv))⟩
  · rintro ⟨hu,cal⟩
    refine ⟨hu,fun v hv => ?_⟩
    rw [(tight hu).mpr cal]
    exact weak n hv

theorem exists_best (n : ℕ) : ∃ u, best n u := by
  obtain ⟨u,hu,eq⟩ := (strong n).1
  exact ⟨u,best_iff.mpr ⟨hu,(tight hu).mp eq⟩⟩

theorem attained (h : best n u) : objective n u = E n - n :=
  (tight h.1).mpr (best_iff.mp h).2

theorem read_all (h : best n u) (m : ℤ) :
    (c n m:ℤ) = u (m,1) ∨ (c n m:ℤ) = u (m,1) + 1 := by
  obtain ⟨R,hR⟩ := h.1
  have z := hR (m,0) (by simp [verts])
  simpa [floor_flow,grad,z] using (best_iff.mp h).2 (true,m-1,0)

theorem pair_error (h : best n u) :
    0 ≤ 2*((c n 0:ℤ)+c n 1)-n - (2*(u (0,1)+u (1,1))-n) ∧
    2*((c n 0:ℤ)+c n 1)-n - (2*(u (0,1)+u (1,1))-n) ≤ 4 := by
  have a := read_all h 0
  have b := read_all h 1
  omega

theorem slope_bracket {v : Pt → ℤ} (a : best n u) (b : best (n+1) v) :
    u (0,1) ≤ (c n 0:ℤ) - posMark (OMA.S_oeis_a402155.a (n+1)) ∧
    (c n 0:ℤ) - posMark (OMA.S_oeis_a402155.a (n+1)) ≤ v (0,1) := by
  have x := weak (n+1) a.1
  have y := weak n b.1
  have i := attained a
  have j := attained b
  unfold objective at x y i j
  push_cast at x j
  constructor <;> linarith only [x,y,i,j,increment n]

/-- The exact first differences of the optimum are nondecreasing. -/
theorem monotone_price : Monotone (fun n : ℕ => (c n 0:ℤ)-posMark (a (n+1))) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨_,u⟩ := exists_best n
  obtain ⟨_,v⟩ := exists_best (n+1)
  obtain ⟨_,w⟩ := exists_best (n+1+1)
  exact (slope_bracket u v).2.trans (slope_bracket v w).1

/-- A negative landing cannot be followed by a positive one without an
intervening zero. The assertion includes all lengths of the interval. -/
theorem separated {i j : ℕ} (h : i < j) (a₁ : a (i+1) < 0) (a₂ : 0 < a (j+1)) :
    ∃ k : ℕ, i+1 < k ∧ k < j+1 ∧ a k = 0 := by
  have m := monotone_price h.le
  simp only [posMark,if_neg (not_lt.mpr a₁.le),if_pos a₂] at m
  by_contra bad
  have eq : ∀ l, i+1 ≤ l → l ≤ j → c l 0 = c i 0 := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base =>
      intro _
      rw [RotorCycles.hits_step,if_neg a₁.ne,Nat.add_zero]
    | succ k hk ih =>
      intro le
      have ne : a (k+1) ≠ 0 := fun e => bad ⟨k+1,by omega,by omega,e⟩
      rw [RotorCycles.hits_step,if_neg ne,Nat.add_zero,ih (by omega)]
  have := eq j h le_rfl
  omega

/-- An equivalent two-site test using only scalar maximizers. -/
theorem score_iff_scalar :
    (∃ B : ℤ, ∀ n : ℕ, |2*((c n 0:ℤ)+c n 1)-n| ≤ B) ↔
    (∃ B : ℤ, ∀ (n : ℕ) (u : Pt → ℤ), best n u → |2*(u (0,1)+u (1,1))-n| ≤ B) := by
  constructor
  · rintro ⟨B,b⟩
    refine ⟨B+4,fun n u h => ?_⟩
    have x := pair_error h
    have y := abs_le.mp (b n)
    rw [abs_le]
    omega
  · rintro ⟨B,b⟩
    refine ⟨B+4,fun n => ?_⟩
    obtain ⟨u,h⟩ := exists_best n
    have x := pair_error h
    have y := abs_le.mp (b n u h)
    rw [abs_le]
    omega

end RotorDual
end

-- === Capacity Legendre Bridge for R4.H2 ===
noncomputable section
namespace RotorCapR4H2
open Finset OMA.S_oeis_a402155

private def capSet (k : ℤ) : Set ℕ :=
  {d : ℕ | ∃ u : RotorDual.Pt → ℤ, RotorDual.Compact u ∧ u (0, 1) = k ∧ RotorDual.dirichlet u = (d : ℤ)}

private def Phi (k : ℤ) : ℕ := sInf (capSet k)

private lemma dirichlet_nonneg {u : RotorDual.Pt → ℤ} (hu : RotorDual.Compact u) :
    0 ≤ RotorDual.dirichlet u := by
  obtain ⟨R, hR⟩ := hu
  rw [RotorDual.dirichlet_eq hR]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma capSet_nonempty (k : ℤ) : (capSet k).Nonempty := by
  let u : RotorDual.Pt → ℤ := fun p => if p = (0, 1) then k else 0
  have hu : RotorDual.InBox 2 u := by
    intro p hp
    have hne : p ≠ (0, 1) := by
      intro h; subst h; apply hp; simp [RotorDual.verts]
    simp [u, hne]
  have hnn : 0 ≤ RotorDual.dirichlet u := dirichlet_nonneg ⟨2, hu⟩
  refine ⟨(RotorDual.dirichlet u).toNat, u, ⟨2, hu⟩, by simp [u], ?_⟩
  omega

private lemma capacity_attained (k : ℤ) :
    ∃ u : RotorDual.Pt → ℤ, RotorDual.Compact u ∧ u (0, 1) = k ∧ RotorDual.dirichlet u = (Phi k : ℤ) :=
  Nat.sInf_mem (capSet_nonempty k)

private lemma capacity_le {u : RotorDual.Pt → ℤ} (hu : RotorDual.Compact u) :
    (Phi (u (0, 1)) : ℤ) ≤ RotorDual.dirichlet u := by
  have hnn : 0 ≤ RotorDual.dirichlet u := dirichlet_nonneg hu
  have hmem : (RotorDual.dirichlet u).toNat ∈ capSet (u (0, 1)) :=
    ⟨u, hu, rfl, by omega⟩
  have hle : Phi (u (0, 1)) ≤ (RotorDual.dirichlet u).toNat := Nat.sInf_le hmem
  omega

private lemma Phi_zero : Phi 0 = 0 := by
  have h0 : 0 ∈ capSet 0 := by
    refine ⟨fun _ => 0, ⟨1, fun _ _ => rfl⟩, rfl, ?_⟩
    rw [RotorDual.dirichlet_eq (R := 1) (fun _ _ => rfl)]
    refine Finset.sum_eq_zero fun ⟨b, x, y⟩ _ => by cases b <;> simp [RotorDual.grad]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

private lemma legendre_le (n : ℕ) (k : ℤ) :
    2 * (n : ℤ) * k - (Phi k : ℤ) ≤ RotorDual.E n - (n : ℤ) := by
  obtain ⟨u, hu, hu1, hdir⟩ := capacity_attained k
  have hw := RotorDual.weak n hu
  unfold RotorDual.objective at hw
  rw [hu1, hdir] at hw
  exact hw

private lemma legendre_attained {n : ℕ} {u : RotorDual.Pt → ℤ} (hu : RotorDual.best n u) :
    RotorDual.dirichlet u = (Phi (u (0, 1)) : ℤ) ∧
    2 * (n : ℤ) * u (0, 1) - (Phi (u (0, 1)) : ℤ) = RotorDual.E n - (n : ℤ) ∧
    (Phi (u (0, 1)) : ℤ) - (Phi (u (0, 1) - 1) : ℤ) ≤ 2 * (n : ℤ) ∧
    2 * (n : ℤ) ≤ (Phi (u (0, 1) + 1) : ℤ) - (Phi (u (0, 1)) : ℤ) := by
  have hatt := RotorDual.attained hu
  unfold RotorDual.objective at hatt
  have hle := capacity_le hu.1
  have hleg := legendre_le n (u (0, 1))
  have hdir : RotorDual.dirichlet u = (Phi (u (0, 1)) : ℤ) := by omega
  have heq : 2 * (n : ℤ) * u (0, 1) - (Phi (u (0, 1)) : ℤ) = RotorDual.E n - (n : ℤ) := by omega
  have hprev := legendre_le n (u (0, 1) - 1)
  have hnext := legendre_le n (u (0, 1) + 1)
  exact ⟨hdir, heq, by linarith, by linarith⟩

private lemma compact_iff_finset (u : ℤ × ℤ → ℤ) :
    (∃ S : Finset (ℤ × ℤ), ∀ p, u p ≠ 0 → p ∈ S ∧ 1 ≤ p.2) ↔ RotorDual.Compact u := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨((S.sup (fun p => p.1.natAbs + p.2.natAbs) : ℕ) : ℤ) + 2, fun p hp => ?_⟩
    by_contra hne
    obtain ⟨hm, hy⟩ := hS p hne
    have hle : p.1.natAbs + p.2.natAbs ≤ S.sup (fun q => q.1.natAbs + q.2.natAbs) :=
      Finset.le_sup (f := fun q => q.1.natAbs + q.2.natAbs) hm
    apply hp
    simp only [RotorDual.verts, mem_product, mem_Icc]
    omega
  · rintro ⟨R, hR⟩
    refine ⟨RotorDual.verts R, fun p hne => ?_⟩
    have hm : p ∈ RotorDual.verts R := by
      by_contra hno
      exact hne (hR p hno)
    exact ⟨hm, (mem_Icc.mp (mem_product.mp hm).2).1⟩

private lemma dirichlet_eq_finsum_pt {u : ℤ × ℤ → ℤ} (hu : RotorDual.Compact u) :
    (∑ᶠ p : ℤ × ℤ, ((u (p.1 + 1, p.2) - u p) ^ 2 + (u (p.1, p.2 + 1) - u p) ^ 2 : ℤ)) =
      RotorDual.dirichlet u := by
  obtain ⟨R0, hR0⟩ := hu
  set R : ℤ := max R0 0 + 1
  have hR : RotorDual.InBox R u := RotorDual.in_larger hR0 (by omega)
  set fH : ℤ × ℤ → ℤ := fun p => (u (p.1 + 1, p.2) - u p) ^ 2
  set fV : ℤ × ℤ → ℤ := fun p => (u (p.1, p.2 + 1) - u p) ^ 2
  let SH : Finset (ℤ × ℤ) := (RotorDual.vedges R).image (fun e => (e.2.1, e.2.2 + 1))
  let SV : Finset (ℤ × ℤ) := (RotorDual.hedges R).image (fun e => (e.2.1 + 1, e.2.2))
  have hsuppH : Function.support fH ⊆ (SH : Set (ℤ × ℤ)) := by
    intro ⟨a, b⟩ hab
    have hne : u (a + 1, b) ≠ 0 ∨ u (a, b) ≠ 0 := by
      by_contra h; push Not at h; apply hab; simp [fH, h.1, h.2]
    have hbounds : -R0 - 1 ≤ a ∧ a ≤ R0 ∧ 1 ≤ b ∧ b ≤ R0 := by
      rcases hne with h1 | h2
      · have hm : (a + 1, b) ∈ RotorDual.verts R0 := by by_contra hno; exact h1 (hR0 _ hno)
        simp only [RotorDual.verts, mem_product, mem_Icc] at hm; omega
      · have hm : (a, b) ∈ RotorDual.verts R0 := by by_contra hno; exact h2 (hR0 _ hno)
        simp only [RotorDual.verts, mem_product, mem_Icc] at hm; omega
    simp only [SH, Finset.mem_coe, Finset.mem_image]
    refine ⟨(false, a, b - 1), ?_, by ext <;> simp⟩
    simp only [RotorDual.vedges, mem_product, mem_singleton, mem_Icc]
    exact ⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hsuppV : Function.support fV ⊆ (SV : Set (ℤ × ℤ)) := by
    intro ⟨a, b⟩ hab
    have hne : u (a, b + 1) ≠ 0 ∨ u (a, b) ≠ 0 := by
      by_contra h; push Not at h; apply hab; simp [fV, h.1, h.2]
    have hbounds : -R0 ≤ a ∧ a ≤ R0 ∧ 0 ≤ b ∧ b ≤ R0 := by
      rcases hne with h1 | h2
      · have hm : (a, b + 1) ∈ RotorDual.verts R0 := by by_contra hno; exact h1 (hR0 _ hno)
        simp only [RotorDual.verts, mem_product, mem_Icc] at hm; omega
      · have hm : (a, b) ∈ RotorDual.verts R0 := by by_contra hno; exact h2 (hR0 _ hno)
        simp only [RotorDual.verts, mem_product, mem_Icc] at hm; omega
    simp only [SV, Finset.mem_coe, Finset.mem_image]
    refine ⟨(true, a - 1, b), ?_, by ext <;> simp⟩
    simp only [RotorDual.hedges, mem_product, mem_singleton, mem_Icc]
    exact ⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hfinH : (Function.support fH).Finite := SH.finite_toSet.subset hsuppH
  have hfinV : (Function.support fV).Finite := SV.finite_toSet.subset hsuppV
  have hadd : (∑ᶠ p : ℤ × ℤ, (fH p + fV p)) = (∑ᶠ p, fH p) + (∑ᶠ p, fV p) :=
    finsum_add_distrib hfinH hfinV
  have hsumH : (∑ᶠ p, fH p) = ∑ e ∈ RotorDual.vedges R, (RotorDual.grad u e) ^ 2 := by
    rw [finsum_eq_sum_of_support_subset _ hsuppH, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro ⟨b, x, y⟩ he
      have hb : b = false := by simp only [RotorDual.vedges, mem_product, mem_singleton] at he; exact he.1
      subst hb
      simp only [RotorDual.grad, Bool.false_eq_true, ↓reduceIte, fH]
      ring
    · intro ⟨b1, x1, y1⟩ h1 ⟨b2, x2, y2⟩ h2 heq
      have hb1 : b1 = false := by
        simp only [Finset.mem_coe, RotorDual.vedges, mem_product, mem_singleton] at h1; exact h1.1
      have hb2 : b2 = false := by
        simp only [Finset.mem_coe, RotorDual.vedges, mem_product, mem_singleton] at h2; exact h2.1
      subst hb1; subst hb2
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨trivial, by omega, by omega⟩
  have hsumV : (∑ᶠ p, fV p) = ∑ e ∈ RotorDual.hedges R, (RotorDual.grad u e) ^ 2 := by
    rw [finsum_eq_sum_of_support_subset _ hsuppV, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro ⟨b, x, y⟩ he
      have hb : b = true := by simp only [RotorDual.hedges, mem_product, mem_singleton] at he; exact he.1
      subst hb
      simp only [RotorDual.grad, ↓reduceIte, fV]
    · intro ⟨b1, x1, y1⟩ h1 ⟨b2, x2, y2⟩ h2 heq
      have hb1 : b1 = true := by
        simp only [Finset.mem_coe, RotorDual.hedges, mem_product, mem_singleton] at h1; exact h1.1
      have hb2 : b2 = true := by
        simp only [Finset.mem_coe, RotorDual.hedges, mem_product, mem_singleton] at h2; exact h2.1
      subst hb1; subst hb2
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨trivial, by omega, by omega⟩
  have hdisj : Disjoint (RotorDual.hedges R) (RotorDual.vedges R) := by
    rw [Finset.disjoint_left]
    intro ⟨b, x, y⟩ h1 h2
    have hb1 : b = true := by simp only [RotorDual.hedges, mem_product, mem_singleton] at h1; exact h1.1
    have hb2 : b = false := by simp only [RotorDual.vedges, mem_product, mem_singleton] at h2; exact h2.1
    rw [hb1] at hb2; exact Bool.noConfusion hb2
  rw [RotorDual.dirichlet_eq hR, RotorDual.edges, Finset.sum_union hdisj, ← hsumV, ← hsumH]
  change (∑ᶠ p : ℤ × ℤ, (fH p + fV p)) = _
  rw [hadd, add_comm]

private lemma Phi_eq_intrinsic (k : ℤ) :
    sInf {d : ℕ | ∃ u : ℤ × ℤ → ℤ,
      (∃ S : Finset (ℤ × ℤ), ∀ p, u p ≠ 0 → p ∈ S ∧ 1 ≤ p.2) ∧
      u (0, 1) = k ∧
      (∑ᶠ p : ℤ × ℤ,
        ((u (p.1 + 1, p.2) - u p) ^ 2 + (u (p.1, p.2 + 1) - u p) ^ 2 : ℤ)) = (d : ℤ)} = Phi k := by
  unfold Phi capSet
  congr 1
  ext d
  constructor
  · rintro ⟨u, hS, hu1, hE⟩
    have hc : RotorDual.Compact u := (compact_iff_finset u).mp hS
    exact ⟨u, hc, hu1, by rw [← dirichlet_eq_finsum_pt hc]; exact hE⟩
  · rintro ⟨u, hc, hu1, hE⟩
    exact ⟨u, (compact_iff_finset u).mpr hc, hu1, by rw [dirichlet_eq_finsum_pt hc]; exact hE⟩

end RotorCapR4H2

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R4.H2 := by
  unfold OMA.R_oeis_a402155_R1_H4_R4.H2
  dsimp only
  simp_rw [RotorCapR4H2.Phi_eq_intrinsic]
  intro n
  obtain ⟨u, hu⟩ := RotorDual.exists_best n
  obtain ⟨_, heq, hlo, hhi⟩ := RotorCapR4H2.legendre_attained hu
  have hread := RotorDual.read_all hu 0
  have hu_nn : 0 ≤ u (0, 1) := by
    by_cases hneg : u (0, 1) < 0
    · exfalso
      have hc0 : (0 : ℤ) ≤ (OMA.S_oeis_a402155.c n 0 : ℤ) := Int.natCast_nonneg _
      have hu_m1 : u (0, 1) = -1 := by rcases hread with h | h <;> omega
      have hzero := RotorCapR4H2.legendre_le n 0
      rw [RotorCapR4H2.Phi_zero] at hzero
      have hPhi_pos : 1 ≤ (RotorCapR4H2.Phi (-1) : ℤ) := by
        obtain ⟨v, ⟨R, hR⟩, hv1, hdir⟩ := RotorCapR4H2.capacity_attained (-1)
        have hR' : RotorDual.InBox (max R 2) v := RotorDual.in_larger hR (le_max_left _ _)
        have h00 : v (0, 0) = 0 := hR' (0, 0) (by simp [RotorDual.verts])
        have he : ((true, (-1 : ℤ), (0 : ℤ)) : RotorDual.Edge) ∈ RotorDual.edges (max R 2) := by
          simp only [RotorDual.edges, RotorDual.hedges, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_Icc, true_and]
          left; omega
        have hle : (RotorDual.grad v (true, -1, 0)) ^ 2 ≤ RotorDual.dirichlet v := by
          rw [RotorDual.dirichlet_eq hR']
          exact Finset.single_le_sum (f := fun e => (RotorDual.grad v e) ^ 2) (fun _ _ => sq_nonneg _) he
        have hgrad : RotorDual.grad v (true, -1, 0) = -1 := by simp [RotorDual.grad, hv1, h00]
        rw [hgrad] at hle; omega
      rw [hu_m1] at heq
      omega
    · omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hu_nn
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [abs_le]; rcases hread with h | h <;> omega
  · rw [← hk]; exact hlo
  · rw [← hk]; exact hhi

end
