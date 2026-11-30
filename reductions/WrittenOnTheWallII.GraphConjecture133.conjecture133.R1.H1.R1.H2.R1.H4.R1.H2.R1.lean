import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1

/-!
# Independent neighbor sets in the triangle-containing radius-two case of Conjecture 133

Let p count vertices of a maximum induced path and let d be the center degree.
Each outer vertex has one parent in the first layer. Its independent neighbors have
distinct parent colors. An outer vertex attaining d independent neighbors has an
unmatched parent and contributes an independent row across the other parent fibers.
At d=p-2 strict excess forces enough such rows in one independent parent neighborhood
to build the grid in H1. The path bound in H1 then rules out this center.

For a higher-degree center, removing its first two layers from independent-neighborhood
witnesses leaves total outer witness size greater than (p-4)n+2, where n is the
order of the full graph. Yet every induced outer subgraph has a vertex whose
independent neighborhood there has at most p-4 elements. Otherwise a rooted
outer path extends through its parent, the center and an unused parent. If only
one parent is missing and meets the initial parent, reversal exposes the other
end. Erasing vertices of small independent-neighborhood size then shows that the
outer layer has at least d+p-1 vertices. In particular the graph has at least
3p-2 vertices. H2 asks for the radius-two bound on this remaining class.

The unique-parent argument follows @MrSeizy's branch analysis in PR #7401. The
triangle and five-cycle branch was isolated in @chris01-dev's PR #14796. Earlier
desk notes by @lucifer1004 and @yy5652-hash identify the triangle-count identity
and the threshold case with at most d(d-1) outer vertices, respectively.
The independent-neighborhood deletion estimate adapts the proof in PR #14796.
-/

namespace Graph133TriangleBranch

namespace OMAGraph133RadiusLayers

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Two distinct vertices have at most one common neighbour when there is no square. -/
theorem common_eq (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {x p s t : V}
    (hs : G.Adj x s) (hsp : G.Adj s p) (ht : G.Adj x t)
    (htp : G.Adj t p) (hxp : x ≠ p) : s = t := by
  by_contra hst
  exact hC ⟨x, s, p, t, hs.ne, hxp, ht.ne, hsp.ne, hst,
    htp.ne.symm, hs, hsp, htp.symm, ht.symm⟩

/-- The three layers cover the vertex set and are mutually disjoint. -/
theorem layer_partition (c x : V) :
    (x = c ∨ G.Adj c x ∨ (x ≠ c ∧ ¬ G.Adj c x)) ∧
    ¬ (x = c ∧ G.Adj c x) ∧
    ¬ (x = c ∧ (x ≠ c ∧ ¬ G.Adj c x)) ∧
    ¬ (G.Adj c x ∧ (x ≠ c ∧ ¬ G.Adj c x)) := by
  classical
  constructor
  · by_cases hxc : x = c
    · exact Or.inl hxc
    · by_cases h : G.Adj c x
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hxc, h⟩)
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, hadj⟩
      exact G.irrefl hadj
    · exact fun h => h.2.1 h.1
    · exact fun h => h.2.2 h.1

/-- At an eccentricity-at-most-two center an outer vertex has extended distance two. -/
theorem outer_edist_two {c x : V} (hc : G.eccent c ≤ 2)
    (hx : (x ≠ c ∧ ¬ G.Adj c x)) : G.edist c x = 2 := by
  apply le_antisymm (G.edist_le_eccent.trans hc)
  by_contra h
  have hd : G.edist c x ≤ 1 := ENat.lt_two_iff.mp (lt_of_not_ge h)
  rcases (G.edist_le_one_iff_adj_or_eq).mp hd with he | he
  · exact hx.2 he
  · exact hx.1 he.symm

/-- Every outer vertex has a unique parent among the root's neighbors. -/
theorem outer_has_unique_parent (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    {c x : V} (hc : G.eccent c ≤ 2) (hx : (x ≠ c ∧ ¬ G.Adj c x)) :
    ∃! a, (G.Adj c a ∧ G.Adj a x) := by
  obtain ⟨_, _, a, ha⟩ := (G.edist_eq_two_iff.mp
    (outer_edist_two G hc hx))
  have hpa := G.mem_commonNeighbors.mp ha
  refine ⟨a, ⟨hpa.1, hpa.2.symm⟩, ?_⟩
  intro b hb
  exact common_eq G hC hb.1 hb.2 hpa.1 hpa.2.symm hx.1.symm

/-- Every outer vertex has at most one neighbor in any fixed parent fiber. -/
theorem fixed_fiber_neighbor_unique (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {c x y z b : V}
    (hx : (x ≠ c ∧ ¬ G.Adj c x)) (hy : (G.Adj c b ∧ G.Adj b y)) (hz : (G.Adj c b ∧ G.Adj b z))
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  exact common_eq G hC hxy hy.2.symm hxz hz.2.symm
    (fun he => hx.2 (he.symm ▸ hy.1))

end OMAGraph133RadiusLayers

namespace OMAGraph133Triangle
open SimpleGraph Finset OMAGraph133RadiusLayers
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1
variable {V : Type*}

/-- Parent colors are injective on any independent neighborhood of an outer vertex. -/
theorem independent_neighborhood_colors (G : SimpleGraph V) (c : V)
    (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    {x : V} (hx : (x ≠ c ∧ ¬ G.Adj c x)) (L : Finset V)
    (hN : ∀ y ∈ L, G.Adj x y) (hI : G.IsIndepSet (L : Set V)) :
    ∃ f : V → V,
      (∀ y ∈ L, G.Adj c (f y)) ∧
      (∀ y ∈ L, G.Adj c y → f y = y) ∧
      (∀ y ∈ L, (y ≠ c ∧ ¬ G.Adj c y) → (G.Adj c (f y) ∧ G.Adj (f y) y)) ∧
      Set.InjOn f (L : Set V) := by
  classical
  let f : V → V := fun y =>
    if hy : (y ≠ c ∧ ¬ G.Adj c y) then Classical.choose (outer_has_unique_parent G hC hc hy).exists
    else y
  have hPar (y : V) (hy : (y ≠ c ∧ ¬ G.Adj c y)) : (G.Adj c (f y) ∧ G.Adj (f y) y) := by
    simp only [f,dif_pos hy]
    exact Classical.choose_spec (outer_has_unique_parent G hC hc hy).exists
  have hInp (y : V) (hy : G.Adj c y) : f y = y := by
    have hno : ¬ (y ≠ c ∧ ¬ G.Adj c y) := fun h => h.2 hy
    simp only [f,dif_neg hno]
  have hInner (y : V) (hy : y ∈ L) (hyO : ¬ (y ≠ c ∧ ¬ G.Adj c y)) : G.Adj c y := by
    have hne : y ≠ c := by
      intro heq
      have hadj := hN y hy
      rw [heq] at hadj
      exact hx.2 hadj.symm
    by_contra hn
    exact hyO ⟨hne,hn⟩
  have hRoot (y : V) (hy : y ∈ L) : G.Adj c (f y) := by
    by_cases hyO : (y ≠ c ∧ ¬ G.Adj c y)
    · exact (hPar y hyO).1
    · have hyI := hInner y hy hyO
      rw [hInp y hyI]
      exact hyI
  refine ⟨f,hRoot,fun y _ hy => hInp y hy,fun y _ hy => hPar y hy,?_⟩
  intro y hy z hz heq
  have hyL : y ∈ L := Finset.mem_coe.mp hy
  have hzL : z ∈ L := Finset.mem_coe.mp hz
  by_cases hyO : (y ≠ c ∧ ¬ G.Adj c y) <;> by_cases hzO : (z ≠ c ∧ ¬ G.Adj c z)
  · have hzAdj : G.Adj z (f y) := by
      rw [heq]
      exact (hPar z hzO).2.symm
    exact common_eq G hC (hN y hyL) (hPar y hyO).2.symm (hN z hzL) hzAdj
      (fun he => hx.2 (he.symm ▸ (hPar y hyO).1))
  · have hzI := hInner z hzL hzO
    have hne : y ≠ z := fun he => hyO.2 (he.symm ▸ hzI)
    have hadj : G.Adj y z := by
      rw [← hInp z hzI, ← heq]
      exact (hPar y hyO).2.symm
    exact (hI hy hz hne hadj).elim
  · have hyI := hInner y hyL hyO
    have hne : y ≠ z := fun he => hzO.2 (he ▸ hyI)
    have hadj : G.Adj y z := by
      rw [← hInp y hyI, heq]
      exact (hPar z hzO).2
    exact (hI hy hz hne hadj).elim
  · rw [hInp y (hInner y hyL hyO),hInp z (hInner z hzL hzO)] at heq
    exact heq

/-- The neighborhood independence number of every outer vertex is at most the center degree. -/
theorem outer_indepNeighbors_le [Fintype V] (G : SimpleGraph V) (c : V)
    (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    {x : V} (hx : (x ≠ c ∧ ¬ G.Adj c x)) :
    G.indepNeighborsCard x ≤ Nat.card (G.neighborSet c) := by
  classical
  obtain ⟨L,hN,hI,hCard⟩ := exists_indepNeighbors G x
  obtain ⟨f,hRoot,_,_,hInj⟩ := independent_neighborhood_colors G c hC hc hx L hN hI
  have hsub : L.image f ⊆ G.neighborFinset c := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact (G.mem_neighborFinset c _).mpr (hRoot y hy)
  have hCardImage : (L.image f).card = L.card := Finset.card_image_iff.mpr hInj
  have hle := Finset.card_le_card hsub
  rw [hCardImage,hCard,G.card_neighborFinset_eq_degree,← G.card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card] at hle
  exact hle

/-- A saturated outer vertex has a single independent witness containing one
neighbor in every other parent fiber, uniquely determined inside the witness. -/
theorem saturated_outer_witness [Fintype V] (G : SimpleGraph V) (c : V)
    (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    {x a : V} (hx : (x ≠ c ∧ ¬ G.Adj c x)) (ha : (G.Adj c a ∧ G.Adj a x))
    (hSat : G.indepNeighborsCard x = Nat.card (G.neighborSet c)) :
    ∃ L : Finset V, (∀ y ∈ L, G.Adj x y) ∧ G.IsIndepSet (L : Set V) ∧
      (∀ b : V, G.Adj c b → b ≠ a →
        ∃! y, y ∈ L ∧ (y ≠ c ∧ ¬ G.Adj c y) ∧ G.Adj b y) := by
  classical
  obtain ⟨L,hN,hI,hCard⟩ := exists_indepNeighbors G x
  obtain ⟨f,hRoot,hInp,hPar,hInj⟩ := independent_neighborhood_colors G c hC hc hx L hN hI
  have hsub : L.image f ⊆ G.neighborFinset c := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact (G.mem_neighborFinset c _).mpr (hRoot y hy)
  have hCardImage : (L.image f).card = L.card := Finset.card_image_iff.mpr hInj
  have hEq : L.image f = G.neighborFinset c := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hCardImage,hCard,hSat,Nat.card_eq_fintype_card,
      G.card_neighborFinset_eq_degree,G.card_neighborSet_eq_degree]
  refine ⟨L,hN,hI,?_⟩
  intro b hb hba
  have hbim : b ∈ L.image f := hEq.symm ▸ (G.mem_neighborFinset c b).mpr hb
  obtain ⟨y,hy,hyf⟩ := Finset.mem_image.mp hbim
  have hyO : (y ≠ c ∧ ¬ G.Adj c y) := by
    by_contra hn
    have hyne : y ≠ c := by
      intro he
      have hh := hN y hy
      rw [he] at hh
      exact hx.2 hh.symm
    have hyI : G.Adj c y := by
      by_contra hh
      exact hn ⟨hyne,hh⟩
    have hya : y = a := common_eq G hC hyI (hN y hy).symm ha.1 ha.2 hx.1.symm
    exact hba (hyf.symm.trans ((hInp y hy hyI).trans hya))
  have hyB : G.Adj b y := by
    have h := (hPar y hy hyO).2
    rw [hyf] at h
    exact h
  refine ⟨y,⟨hy,hyO,hyB⟩,?_⟩
  intro z hz
  exact common_eq G hC (hN z hz.1) hz.2.2.symm (hN y hy) hyB.symm
    (fun he => hx.2 (he.symm ▸ hb))

/-- In the center's neighborhood, each vertex has at most one neighbor inside that neighborhood. -/
theorem center_neighbor_matching (G : SimpleGraph V) (c : V)
    (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {a b b' : V}
    (ha : G.Adj c a) (hb : G.Adj c b) (hb' : G.Adj c b')
    (hab : G.Adj a b) (hab' : G.Adj a b') : b = b' :=
  common_eq G hC hab hb.symm hab' hb'.symm ha.ne.symm

/-- A saturated outer vertex's parent is isolated in the center-neighbor matching. -/
theorem saturated_parent_unmatched [Fintype V] (G : SimpleGraph V) (c : V)
    (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    {x a b : V} (hx : (x ≠ c ∧ ¬ G.Adj c x)) (ha : (G.Adj c a ∧ G.Adj a x))
    (hSat : G.indepNeighborsCard x = Nat.card (G.neighborSet c))
    (hb : G.Adj c b) (hba : b ≠ a) : ¬ G.Adj a b := by
  intro hab
  obtain ⟨L,hN,_,hW⟩ := saturated_outer_witness G c hC hc hx ha hSat
  obtain ⟨y,⟨hy,hyO,hyB⟩⟩ := (hW b hb hba).exists
  have hay : a ≠ y := fun he => hyO.2 (he ▸ ha.1)
  have hbx : b ≠ x := fun he => hx.2 (he ▸ hb)
  exact hC ⟨a,b,y,x,hba.symm,hay,ha.2.ne,hyB.ne,hbx,(hN y hy).ne.symm,
    hab,hyB,(hN y hy).symm,ha.2.symm⟩

end OMAGraph133Triangle

namespace OMAGraph133Triangle
open SimpleGraph Finset OMAGraph133RadiusLayers
variable {V : Type*} [Fintype V]

/-- Given saturated hubs in one parent fiber and selected other parents,
extract injective cells with exact incidences and independent rows. -/
theorem extract_triangle_grid (G : SimpleGraph V) (c : V)
    (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (a : V) (ha : G.Adj c a) (k m : ℕ)
    (u : Fin k ↪ V) (b : Fin m ↪ V)
    (hRow : ∀ i, ((u i) ≠ c ∧ ¬ G.Adj c (u i)) ∧ G.Adj a (u i) ∧
      G.indepNeighborsCard (u i) = Nat.card (G.neighborSet c))
    (hCol : ∀ j, G.Adj c (b j) ∧ b j ≠ a) :
    ∃ w : (Fin k × Fin m) ↪ V,
      (∀ i j, ((w (i,j)) ≠ c ∧ ¬ G.Adj c (w (i,j)))) ∧
      (∀ i j, u i ≠ b j) ∧
      (∀ i i' j, u i ≠ w (i',j)) ∧
      (∀ j i j', b j ≠ w (i,j')) ∧
      (∀ i j, ¬ G.Adj (u i) (b j)) ∧
      (∀ i j i', G.Adj (w (i,j)) (u i') ↔ i = i') ∧
      (∀ i j j', G.Adj (w (i,j)) (b j') ↔ j = j') ∧
      (∀ i j j', ¬ G.Adj (w (i,j)) (w (i,j'))) ∧
      (∀ i j r j₁ j₂, G.Adj (w (i,j)) (w (r,j₁)) →
        G.Adj (w (i,j)) (w (r,j₂)) → j₁ = j₂) ∧
      (∀ i j s i₁ i₂, G.Adj (w (i,j)) (w (i₁,s)) →
        G.Adj (w (i,j)) (w (i₂,s)) → i₁ = i₂) := by
  classical
  have hex (i : Fin k) := saturated_outer_witness G c hC hc (hRow i).1
    ⟨ha,(hRow i).2.1⟩ (hRow i).2.2
  choose L hN hI hCell using hex
  let w0 (p : Fin k × Fin m) : V :=
    Classical.choose ((hCell p.1 (b p.2) (hCol p.2).1 (hCol p.2).2).exists)
  have hWMem (i : Fin k) (j : Fin m) : w0 (i,j) ∈ L i :=
    (Classical.choose_spec ((hCell i (b j) (hCol j).1 (hCol j).2).exists)).1
  have hWOuter (i : Fin k) (j : Fin m) : ((w0 (i,j)) ≠ c ∧ ¬ G.Adj c (w0 (i,j))) :=
    (Classical.choose_spec ((hCell i (b j) (hCol j).1 (hCol j).2).exists)).2.1
  have hWCol (i : Fin k) (j : Fin m) : G.Adj (b j) (w0 (i,j)) :=
    (Classical.choose_spec ((hCell i (b j) (hCol j).1 (hCol j).2).exists)).2.2
  have hWRow (i : Fin k) (j : Fin m) : G.Adj (u i) (w0 (i,j)) :=
    hN i _ (hWMem i j)
  have hAW (i : Fin k) (j : Fin m) : a ≠ w0 (i,j) :=
    fun heq => (hWOuter i j).2 (heq ▸ ha)
  have hwInj : Function.Injective w0 := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ heq
    have hYCol : G.Adj (b j') (w0 (i,j)) := by
      rw [heq]
      exact hWCol i' j'
    have hYRow : G.Adj (u i') (w0 (i,j)) := by
      rw [heq]
      exact hWRow i' j'
    have hj := b.injective (common_eq G hC (hCol j).1 (hWCol i j) (hCol j').1 hYCol
      (hWOuter i j).1.symm)
    have hi := u.injective (common_eq G hC (hRow i).2.1 (hWRow i j)
      (hRow i').2.1 hYRow (hAW i j))
    exact Prod.ext hi hj
  let w : (Fin k × Fin m) ↪ V := ⟨w0,hwInj⟩
  have hu_b (i : Fin k) (j : Fin m) : u i ≠ b j :=
    fun heq => (hRow i).1.2 (heq.symm ▸ (hCol j).1)
  have hu_w (i i' : Fin k) (j : Fin m) : u i ≠ w (i',j) := by
    intro heq
    have h : G.Adj a (w (i',j)) := heq ▸ (hRow i).2.1
    have he := common_eq G hC ha h (hCol j).1 (hWCol i' j) (hWOuter i' j).1.symm
    exact (hCol j).2 he.symm
  have hb_w (j : Fin m) (i : Fin k) (j' : Fin m) : b j ≠ w (i,j') := by
    intro heq
    have hh : G.Adj c (w (i,j')) := heq ▸ (hCol j).1
    exact (hWOuter i j').2 hh
  refine ⟨w,hWOuter,hu_b,hu_w,hb_w,?_,?_,?_,?_,?_,?_⟩
  · intro i j h
    have he := common_eq G hC ha (hRow i).2.1 (hCol j).1 h.symm (hRow i).1.1.symm
    exact (hCol j).2 he.symm
  · intro i j i'
    constructor
    · intro hadj
      exact u.injective (common_eq G hC (hRow i).2.1 (hWRow i j)
        (hRow i').2.1 hadj.symm (hAW i j))
    · rintro rfl
      exact (hWRow i j).symm
  · intro i j j'
    constructor
    · intro hadj
      exact b.injective (common_eq G hC (hCol j).1 (hWCol i j) (hCol j').1 hadj.symm
        (hWOuter i j).1.symm)
    · rintro rfl
      exact (hWCol i j).symm
  · intro i j j' h
    exact hI i (Finset.mem_coe.mpr (hWMem i j)) (Finset.mem_coe.mpr (hWMem i j')) h.ne h
  · intro i j r j₁ j₂ h₁ h₂
    have he := common_eq G hC h₁ (hWRow r j₁).symm h₂ (hWRow r j₂).symm (hu_w r i j).symm
    exact congrArg Prod.snd (w.injective he)
  · intro i j s i₁ i₂ h₁ h₂
    have he := common_eq G hC h₁ (hWCol i₁ s).symm h₂ (hWCol i₂ s).symm (hb_w s i j).symm
    exact congrArg Prod.fst (w.injective he)

end OMAGraph133Triangle

namespace Graph133.TriangleCounting

open SimpleGraph
open scoped BigOperators

/-- A finite charging argument: the contribution of a selected outer vertex
    to its parent's independence number is free unless its own value is saturated. -/
theorem charging_bound {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (A B S K : Finset V) (par : V → V) (lam : V → ℕ)
    (hcA : c ∉ A) (hpart : Finset.univ = insert c A ∪ B)
    (hdisj : Disjoint (insert c A) B)
    (hS : S ⊆ B) (hK : K = S.filter (fun x => lam x = A.card))
    (hpar : ∀ x ∈ S, par x ∈ A)
    (hc : lam c ≤ A.card) (hloc : ∀ x ∈ B, lam x ≤ A.card)
    (hparent : ∀ a ∈ A, lam a ≤ 1 + (S.filter (fun x => par x = a)).card) :
    (∑ v, lam v) ≤ 2 * A.card + A.card * B.card + K.card := by
  classical
  have hfiber : S.card = ∑ a ∈ A, (S.filter (fun x => par x = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => hpar x hx)
  have hparents : (∑ a ∈ A, lam a) ≤ A.card + S.card := by
    calc
      (∑ a ∈ A, lam a) ≤ ∑ a ∈ A, (1 + (S.filter (fun x => par x = a)).card) :=
        Finset.sum_le_sum hparent
      _ = A.card + S.card := by
        rw [Finset.sum_add_distrib, ← hfiber]
        simp
  have hBs : (B.filter (fun x => x ∈ S)) = S := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have hBk : (B.filter (fun x => x ∈ K)) = K := by
    ext x
    simp only [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨hS ?_, h⟩⟩
    rw [hK] at h
    exact (Finset.mem_filter.mp h).1
  have houter : (∑ x ∈ B, lam x) + S.card ≤ A.card * B.card + K.card := by
    have hpoint (x : V) (hx : x ∈ B) :
        lam x + (if x ∈ S then 1 else 0) ≤ A.card + (if x ∈ K then 1 else 0) := by
      have hle := hloc x hx
      by_cases hs : x ∈ S
      · by_cases hsat : lam x = A.card
        · have hk : x ∈ K := by rw [hK]; exact Finset.mem_filter.mpr ⟨hs, hsat⟩
          simp [hs, hk, hsat]
        · have hlt : lam x < A.card := by omega
          split_ifs <;> omega
      · split_ifs <;> omega
    have hineq := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.sum_boole, hBs, hBk] at hineq
    simpa [Nat.mul_comm] using hineq
  rw [hpart, Finset.sum_union hdisj, Finset.sum_insert hcA]
  omega

/-- The saturated selected vertices overload the allowable parents. -/
theorem saturated_fiber_overload {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (A B S K A₀ : Finset V) (par : V → V) (lam : V → ℕ) (R : ℕ)
    (hcA : c ∉ A) (hpart : Finset.univ = insert c A ∪ B)
    (hdisj : Disjoint (insert c A) B)
    (hS : S ⊆ B) (hK : K = S.filter (fun x => lam x = A.card))
    (hpar : ∀ x ∈ S, par x ∈ A)
    (hc : lam c ≤ A.card) (hloc : ∀ x ∈ B, lam x ≤ A.card)
    (hparent : ∀ a ∈ A, lam a ≤ 1 + (S.filter (fun x => par x = a)).card)
    (hKpar : ∀ x ∈ K, par x ∈ A₀)
    (hdense : A.card * Fintype.card V < ∑ v, lam v)
    (hR : A₀.card * R ≤ A.card * (A.card - 1)) :
    ∃ a ∈ A₀, R < (K.filter (fun x => par x = a)).card := by
  classical
  have hbound := charging_bound c A B S K par lam hcA hpart hdisj hS hK hpar hc hloc hparent
  have hn : Fintype.card V = A.card + 1 + B.card := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := by simp
      _ = A.card + 1 + B.card := by
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hcA]
  have hmass : A.card * (A.card - 1) < K.card := by
    have hdense' : A.card * A.card + A.card + A.card * B.card < ∑ v, lam v := by
      simpa only [hn, Nat.mul_add, Nat.mul_one] using hdense
    clear hdense hn
    have hdd : A.card ≤ A.card * A.card := by
      by_cases hz : A.card = 0
      · simp [hz]
      · calc
          A.card = A.card * 1 := by simp
          _ ≤ A.card * A.card := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  by_contra h
  push Not at h
  have hCard := Finset.card_le_mul_card_image_of_maps_to hKpar R h
  rw [Nat.mul_comm R A₀.card] at hCard
  omega

/-- Pure charging with actual neighbourhood-independence witnesses.
    The two distance layers and local cross-degree bound are supplied by the caller.
    A₀ may be the whole parent layer or only its unmatched parents. -/
theorem exists_large_independent_saturated_fiber
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : V) (A B A₀ : Finset V) (par : V → V) (R : ℕ)
    (hA : ∀ x, x ∈ A ↔ G.Adj c x)
    (hpart : Finset.univ = insert c A ∪ B)
    (hdisj : Disjoint (insert c A) B)
    (hC4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d a → a ≠ c → b ≠ d → False)
    (hpar : ∀ x ∈ B, par x ∈ A)
    (hunique : ∀ x ∈ B, ∀ a ∈ A, G.Adj a x → par x = a)
    (hloc : ∀ x ∈ B, G.indepNeighborsCard x ≤ A.card)
    (hA₀ : A₀ ⊆ A)
    (hsupp : ∀ x ∈ B, G.indepNeighborsCard x = A.card → par x ∈ A₀)
    (hdense : A.card * Fintype.card V < ∑ v, G.indepNeighborsCard v)
    (hR : A₀.card * R ≤ A.card * (A.card - 1)) :
    ∃ a ∈ A₀, a ∈ A ∧ ∃ U : Finset V, R < U.card ∧
      (∀ x ∈ U, x ∈ B ∧ G.Adj a x ∧ G.indepNeighborsCard x = A.card ∧ par x = a) ∧
      G.IsIndepSet (U : Set V) := by
  classical
  have hcA : c ∉ A := fun h => G.irrefl ((hA c).mp h)
  have hI : ∀ v : V, ∃ I : Finset V, (∀ x ∈ I, G.Adj v x) ∧
      G.IsIndepSet (I : Set V) ∧ I.card = G.indepNeighborsCard v :=
    fun v => OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.exists_indepNeighbors G v
  choose I hIadj hIind hIcard using hI
  let S := B.filter (fun x => x ∈ I (par x))
  let K := S.filter (fun x => G.indepNeighborsCard x = A.card)
  have hS : S ⊆ B := Finset.filter_subset _ _
  have hc : G.indepNeighborsCard c ≤ A.card := by
    rw [← hIcard c]
    exact Finset.card_le_card (fun x hx => (hA x).mpr (hIadj c x hx))
  have hinner (a : V) (ha : a ∈ A) : ((I a) \ B).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    have hxI := (Finset.mem_sdiff.mp hx).1
    have hyI := (Finset.mem_sdiff.mp hy).1
    have hxB := (Finset.mem_sdiff.mp hx).2
    have hyB := (Finset.mem_sdiff.mp hy).2
    have hpartition (v : V) (hv : v ∉ B) : v = c ∨ v ∈ A := by
      have hz : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
      rw [hpart, Finset.mem_union, Finset.mem_insert] at hz
      exact hz.resolve_right hv
    by_contra hne
    rcases hpartition x hxB with hxc | hxa <;> rcases hpartition y hyB with hyc | hya
    · exact hne (hxc.trans hyc.symm)
    · have hxy : G.Adj x y := by rw [hxc]; exact (hA y).mp hya
      exact hIind a hxI hyI hne hxy
    · have hxy : G.Adj x y := by rw [hyc]; exact ((hA x).mp hxa).symm
      exact hIind a hxI hyI hne hxy
    · exact hC4 a x c y (hIadj a x hxI) ((hA x).mp hxa).symm
        ((hA y).mp hya) (hIadj a y hyI).symm (fun h => hcA (h ▸ ha)) hne
  have hf (a : V) (ha : a ∈ A) :
      I a ∩ B = S.filter (fun x => par x = a) := by
    ext x
    simp only [Finset.mem_inter, S, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hb⟩
      have he := hunique x hb a ha (hIadj a x hi)
      exact ⟨⟨hb, by simpa only [he] using hi⟩, he⟩
    · rintro ⟨⟨hb, hi⟩, he⟩
      exact ⟨by simpa only [he] using hi, hb⟩
  have hparent : ∀ a ∈ A, G.indepNeighborsCard a ≤ 1 +
      (S.filter (fun x => par x = a)).card := by
    intro a ha
    have h := Finset.card_sdiff_add_card_inter (I a) B
    have hi := hinner a ha
    rw [hf a ha, hIcard] at h
    omega
  have hKpar : ∀ x ∈ K, par x ∈ A₀ := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact hsupp x (hS hx'.1) hx'.2
  obtain ⟨a, ha, hcard⟩ := saturated_fiber_overload c A B S K A₀ par
    G.indepNeighborsCard R hcA hpart hdisj hS rfl
    (fun x hx => hpar x (hS hx)) hc hloc hparent hKpar hdense hR
  let U := K.filter (fun x => par x = a)
  have hU (x : V) (hx : x ∈ U) : x ∈ B ∧ x ∈ I a ∧
      G.indepNeighborsCard x = A.card ∧ par x = a := by
    have h1 := Finset.mem_filter.mp hx
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_filter.mp h2.1
    exact ⟨h3.1, by simpa only [h1.2] using h3.2, h2.2, h1.2⟩
  refine ⟨a, ha, hA₀ ha, U, hcard, ?_, ?_⟩
  · intro x hx
    obtain ⟨hb, hi, hs, he⟩ := hU x hx
    exact ⟨hb, hIadj a x hi, hs, he⟩
  · intro x hx y hy hne
    exact hIind a (hU x hx).2.1 (hU y hy).2.1 hne

end Graph133.TriangleCounting

namespace Graph133.CenterColumns

open SimpleGraph Finset OMAGraph133RadiusLayers
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

/-- A maximum independent neighborhood contains every unmatched neighbor.
Each omitted vertex consumes a distinct matched member of this independent
set. After removing an unmatched parent a, the remaining columns B satisfy
|A|+|U| ≤ 2(|B|+1), where U is the set of unmatched parents. -/
theorem select_columns {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : V) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (A U : Finset V)
    (hA : ∀ x, x ∈ A ↔ G.Adj c x)
    (hU : ∀ x, x ∈ U ↔ x ∈ A ∧ ∀ y ∈ A, ¬ G.Adj x y) {a : V} (ha : a ∈ U) :
    ∃ B : Finset V, B ⊆ A.erase a ∧ G.IsIndepSet (B : Set V) ∧
      A.card+U.card ≤ 2*(B.card+1) := by
  classical
  obtain ⟨I, hN, hI, maxI⟩ := exists_indepNeighbors G c
  have sub : I ⊆ A := fun x hx => (hA x).mpr (hN x hx)
  let D := A \ I
  have dom (x : V) (hx : x ∈ D) : ∃ y ∈ I, G.Adj x y := by
    obtain ⟨hxA, hxI⟩ := mem_sdiff.mp hx
    by_contra n
    have free (y : V) (hy : y ∈ I) : ¬ G.Adj x y := fun e => n ⟨y,hy,e⟩
    have indep : G.IsIndepSet (↑(insert x I) : Set V) := by
      intro u hu v hv e
      change u ∈ insert x I at hu
      change v ∈ insert x I at hv
      rcases mem_insert.mp hu with rfl | uI <;> rcases mem_insert.mp hv with rfl | vI
      · exact fun _ => e rfl
      · exact free _ vI
      · exact fun h => free _ uI h.symm
      · exact hI uI vI e
    have le := card_le_indepNeighborsCard G c (insert x I) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact (hA _).mp hxA
      exact hN _ h) indep
    rw [card_insert_of_notMem hxI, maxI] at le
    omega
  have uSub : U ⊆ I := by
    intro x hx
    obtain ⟨xin, isolated⟩ := (hU x).mp hx
    by_contra nx
    obtain ⟨y, hy, hxy⟩ := dom x (mem_sdiff.mpr ⟨xin,nx⟩)
    exact isolated y (sub hy) hxy
  let f (x : V) := if hx : x ∈ D then (dom x hx).choose else c
  have spec (x : V) (hx : x ∈ D) : f x ∈ I ∧ G.Adj x (f x) := by
    simpa [f,hx] using (dom x hx).choose_spec
  have small : D.card ≤ (I \ U).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨yI, xy⟩ := spec x hx
      refine mem_sdiff.mpr ⟨yI, fun yU => ?_⟩
      exact ((hU _).mp yU).2 _ (mem_sdiff.mp hx).1 xy.symm
    · intro x hx y hy eq
      have xc := (hA x).mp (mem_sdiff.mp hx).1
      have yc := (hA y).mp (mem_sdiff.mp hy).1
      have xf := (spec x hx).2
      have yf := (spec y hy).2
      rw [← eq] at yf
      exact common_eq G hC xc xf yc yf ((hN _ (spec x hx).1).ne)
  have lhs := card_sdiff_add_card_eq_card sub
  have rhs := card_sdiff_add_card_eq_card uSub
  change (A \ I).card ≤ (I \ U).card at small
  refine ⟨I.erase a, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨ne, xin⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne, sub xin⟩
  · intro x hx y hy e
    exact hI (mem_erase.mp hx).2 (mem_erase.mp hy).2 e
  · have size := card_erase_add_one (uSub ha)
    omega


end Graph133.CenterColumns

namespace Graph133.TriangleAssembly

open SimpleGraph Finset OMAGraph133RadiusLayers OMAGraph133Triangle
open Graph133.TriangleCounting Graph133.CenterColumns
open scoped BigOperators

/-- At a radius-two center of degree d, mean neighborhood independence
above d forces an independent saturated fiber and a large set of independent
columns. The number u counts unmatched vertices in the center neighborhood. -/
theorem extract_overloaded_grid {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (d : ℕ) (hd : Nat.card (G.neighborSet c) = d)
    (hdense : d * Fintype.card V < ∑ v, G.indepNeighborsCard v) :
    ∃ r b u : ℕ, 0 < u ∧ u ≤ d ∧ d * (d-1) < u * r ∧ d+u ≤ 2*(b+1) ∧
      ∃ row : Fin r ↪ V, ∃ col : Fin b ↪ V, ∃ w : (Fin r × Fin b) ↪ V,
      (∀ i i', ¬ G.Adj (row i) (row i')) ∧
      (∀ j j', ¬ G.Adj (col j) (col j')) ∧
      (∀ i j, ((w (i,j)) ≠ c ∧ ¬ G.Adj c (w (i,j)))) ∧
      (∀ i j, row i ≠ col j) ∧
      (∀ i i' j, row i ≠ w (i',j)) ∧
      (∀ j i j', col j ≠ w (i,j')) ∧
      (∀ i j, ¬ G.Adj (row i) (col j)) ∧
      (∀ i j i', G.Adj (w (i,j)) (row i') ↔ i = i') ∧
      (∀ i j j', G.Adj (w (i,j)) (col j') ↔ j = j') ∧
      (∀ i j j', ¬ G.Adj (w (i,j)) (w (i,j'))) ∧
      (∀ i j i' j₁ j₂, G.Adj (w (i,j)) (w (i',j₁)) →
        G.Adj (w (i,j)) (w (i',j₂)) → j₁ = j₂) ∧
      (∀ i j j' i₁ i₂, G.Adj (w (i,j)) (w (i₁,j')) →
        G.Adj (w (i,j)) (w (i₂,j')) → i₁ = i₂) := by
  classical
  let A := G.neighborFinset c
  let B := Finset.univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x))
  let U := A.filter (fun x => ∀ y ∈ A, ¬ G.Adj x y)
  have hA (x : V) : x ∈ A ↔ G.Adj c x := G.mem_neighborFinset c x
  have hB (x : V) : x ∈ B ↔ (x ≠ c ∧ ¬ G.Adj c x) := by simp [B]
  have hU (x : V) : x ∈ U ↔ x ∈ A ∧ ∀ y ∈ A, ¬ G.Adj x y :=
    Finset.mem_filter
  have hUA : U ⊆ A := fun x hx => ((hU x).mp hx).1
  have hAC : A.card = Nat.card (G.neighborSet c) := by
    rw [Nat.card_eq_fintype_card]
    exact (G.card_neighborFinset_eq_degree c).trans (G.card_neighborSet_eq_degree c).symm
  have hAd : A.card = d := hAC.trans hd
  have hpart : (Finset.univ : Finset V) = insert c A ∪ B := by
    ext x
    rw [Finset.mem_union, Finset.mem_insert, hA, hB]
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ x⟩
    rcases (layer_partition G c x).1 with he | hi | ho
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr ho
  have hdisj : Disjoint (insert c A) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    have ho := (hB x).mp hxB
    rcases Finset.mem_insert.mp hx with he | hi
    · exact ho.1 he
    · exact ho.2 ((hA x).mp hi)
  have hC4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y →
      G.Adj y a → a ≠ b → x ≠ y → False := by
    intro a x b y hax hxb hby hya hab hxy
    exact hC ⟨a, x, b, y, hax.ne, hab, hya.ne.symm, hxb.ne, hxy, hby.ne,
      hax,hxb,hby,hya⟩
  let par (x : V) : V := if hx : (x ≠ c ∧ ¬ G.Adj c x) then
    Classical.choose (outer_has_unique_parent G hC hc hx).exists else c
  have hP (x : V) (hx : x ∈ B) : (G.Adj c (par x) ∧ G.Adj (par x) x) := by
    have ho := (hB x).mp hx
    simp only [par, dif_pos ho]
    exact Classical.choose_spec (outer_has_unique_parent G hC hc ho).exists
  have hpar (x : V) (hx : x ∈ B) : par x ∈ A := (hA _).mpr (hP x hx).1
  have hunique (x : V) (hx : x ∈ B) (a : V) (ha : a ∈ A) (hax : G.Adj a x) :
      par x = a :=
    common_eq G hC (hP x hx).1 (hP x hx).2 ((hA _).mp ha) hax ((hB _).mp hx).1.symm
  have hloc (x : V) (hx : x ∈ B) : G.indepNeighborsCard x ≤ A.card := by
    rw [hAC]
    exact outer_indepNeighbors_le G c hC hc ((hB _).mp hx)
  have hsupp (x : V) (hx : x ∈ B) (hsat : G.indepNeighborsCard x = A.card) :
      par x ∈ U := by
    refine (hU _).mpr ⟨hpar x hx, ?_⟩
    rw [hAC] at hsat
    intro y hy
    by_cases he : y = par x
    · rw [he]
      exact G.irrefl
    · exact saturated_parent_unmatched G c hC hc ((hB _).mp hx) (hP x hx)
        hsat ((hA _).mp hy) he
  let R := (d*(d-1))/U.card
  have hR : U.card * R ≤ A.card*(A.card-1) := by
    rw [hAd]
    simpa only [R, Nat.mul_comm U.card] using Nat.div_mul_le_self (d*(d-1)) U.card
  have hdenA : A.card * Fintype.card V < ∑ v, G.indepNeighborsCard v := by
    rw [hAd]
    exact hdense
  obtain ⟨a, haU, haA, H, hHcard, hH, hHind⟩ :=
    exists_large_independent_saturated_fiber G c A B U par R hA hpart hdisj
      hC4 hpar hunique hloc hUA hsupp hdenA hR
  have hu : 0 < U.card := Finset.card_pos.mpr ⟨a,haU⟩
  have hUr : d*(d-1) < U.card*H.card := by
    have hh : (d*(d-1))/U.card < H.card := hHcard
    have hh' := (Nat.div_lt_iff_lt_mul hu).mp hh
    simpa only [Nat.mul_comm H.card] using hh'
  obtain ⟨C, hCsub, hCind, hCcard⟩ := select_columns G c hC A U hA hU haU
  have huD : U.card ≤ d := by rw [← hAd]; exact Finset.card_le_card hUA
  have hColBound : d + U.card ≤ 2*(C.card+1) := by simpa only [hAd] using hCcard
  let re := (Finset.equivFinOfCardEq (s := H) (rfl : H.card = H.card)).symm
  let ce := (Finset.equivFinOfCardEq (s := C) (rfl : C.card = C.card)).symm
  let row : Fin H.card ↪ V := re.toEmbedding.trans (Function.Embedding.subtype _)
  let col : Fin C.card ↪ V := ce.toEmbedding.trans (Function.Embedding.subtype _)
  have hRow (i : Fin H.card) : ((row i) ≠ c ∧ ¬ G.Adj c (row i)) ∧ G.Adj a (row i) ∧
      G.indepNeighborsCard (row i) = Nat.card (G.neighborSet c) := by
    have hi := hH _ (re i).property
    exact ⟨(hB _).mp hi.1, hi.2.1, hi.2.2.1.trans hAC⟩
  have hCol (j : Fin C.card) : G.Adj c (col j) ∧ col j ≠ a := by
    have hj := Finset.mem_erase.mp (hCsub (ce j).property)
    exact ⟨(hA _).mp hj.2, hj.1⟩
  have hRowInd (i i' : Fin H.card) : ¬ G.Adj (row i) (row i') := by
    intro h
    exact hHind (re i).property (re i').property h.ne h
  have hColInd (j j' : Fin C.card) : ¬ G.Adj (col j) (col j') := by
    intro h
    exact hCind (ce j).property (ce j').property h.ne h
  obtain ⟨w, hwO, hr_c, hr_w, hc_w, hnCross, hwRow, hwCol, hnRow, huwRow, huwCol⟩ :=
    extract_triangle_grid G c hC hc a ((hA _).mp haA) H.card C.card row col hRow hCol
  exact ⟨H.card, C.card, U.card, hu, huD, hUr, hColBound, row, col, w,
    hRowInd, hColInd, hwO, hr_c, hr_w, hc_w, hnCross, hwRow, hwCol, hnRow, huwRow, huwCol⟩

end Graph133.TriangleAssembly

namespace Graph133.OuterFans

open SimpleGraph Finset OMAGraph133RadiusLayers

/-- Each first-layer vertex contributes at most one inner vertex to its
independent neighborhood. Each outer vertex has a unique parent. After
paying for these incidences, the entire remaining independent-neighborhood
excess is witnessed by independent neighbor sets inside the outer layer. -/
theorem localize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : V) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2) (t : ℕ)
    (dense : (t+2) * Fintype.card V < ∑ x, G.indepNeighborsCard x) :
    ∃ W : V → Finset V,
      (∀ x y, y ∈ W x → (x ≠ c ∧ ¬ G.Adj c x) ∧ (y ≠ c ∧ ¬ G.Adj c y) ∧ G.Adj x y) ∧
      (∀ x, G.IsIndepSet (W x : Set V)) ∧
      t * Fintype.card V + 2 < ∑ x, (W x).card := by
  classical
  let A := G.neighborFinset c
  let B := Finset.univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x))
  have hA (x : V) : x ∈ A ↔ G.Adj c x := G.mem_neighborFinset c x
  have hB (x : V) : x ∈ B ↔ (x ≠ c ∧ ¬ G.Adj c x) := by simp [B]
  have hpart : (Finset.univ : Finset V) = insert c A ∪ B := by
    ext x
    rw [Finset.mem_union, Finset.mem_insert, hA, hB]
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ x⟩
    rcases (layer_partition G c x).1 with he | hi | ho
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr ho
  have hdisj : Disjoint (insert c A) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    have ho := (hB x).mp hxB
    rcases Finset.mem_insert.mp hx with he | hi
    · exact ho.1 he
    · exact ho.2 ((hA x).mp hi)
  have hC4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y →
      G.Adj y a → a ≠ b → x ≠ y → False := by
    intro a x b y hax hxb hby hya hab hxy
    exact hC ⟨a, x, b, y, hax.ne, hab, hya.ne.symm, hxb.ne, hxy, hby.ne,
      hax,hxb,hby,hya⟩
  let par (x : V) : V := if hx : (x ≠ c ∧ ¬ G.Adj c x) then
    Classical.choose (outer_has_unique_parent G hC hc hx).exists else c
  have hP (x : V) (hx : x ∈ B) : (G.Adj c (par x) ∧ G.Adj (par x) x) := by
    have ho := (hB x).mp hx
    simp only [par, dif_pos ho]
    exact Classical.choose_spec (outer_has_unique_parent G hC hc ho).exists
  have hpar (x : V) (hx : x ∈ B) : par x ∈ A := (hA _).mpr (hP x hx).1
  have hunique (x : V) (hx : x ∈ B) (a : V) (ha : a ∈ A) (hax : G.Adj a x) :
      par x = a :=
    common_eq G hC (hP x hx).1 (hP x hx).2 ((hA _).mp ha) hax ((hB _).mp hx).1.symm
  have hcA : c ∉ A := fun h => G.irrefl ((hA c).mp h)
  have hI : ∀ v : V, ∃ I : Finset V, (∀ x ∈ I, G.Adj v x) ∧
      G.IsIndepSet (I : Set V) ∧ I.card = G.indepNeighborsCard v :=
    fun v => OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.exists_indepNeighbors G v
  choose I hIadj hIind hIcard using hI
  let S := B.filter (fun x => x ∈ I (par x))
  have hS : S ⊆ B := Finset.filter_subset _ _
  have centerBound : G.indepNeighborsCard c ≤ A.card := by
    rw [← hIcard c]
    exact Finset.card_le_card (fun x hx => (hA x).mpr (hIadj c x hx))
  have hinner (a : V) (ha : a ∈ A) : ((I a) \ B).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    have hxI := (Finset.mem_sdiff.mp hx).1
    have hyI := (Finset.mem_sdiff.mp hy).1
    have hxB := (Finset.mem_sdiff.mp hx).2
    have hyB := (Finset.mem_sdiff.mp hy).2
    have hpartition (v : V) (hv : v ∉ B) : v = c ∨ v ∈ A := by
      have hz : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
      rw [hpart, Finset.mem_union, Finset.mem_insert] at hz
      exact hz.resolve_right hv
    by_contra hne
    rcases hpartition x hxB with hxc | hxa <;> rcases hpartition y hyB with hyc | hya
    · exact hne (hxc.trans hyc.symm)
    · have hxy : G.Adj x y := by rw [hxc]; exact (hA y).mp hya
      exact hIind a hxI hyI hne hxy
    · have hxy : G.Adj x y := by rw [hyc]; exact ((hA x).mp hxa).symm
      exact hIind a hxI hyI hne hxy
    · exact hC4 a x c y (hIadj a x hxI) ((hA x).mp hxa).symm
        ((hA y).mp hya) (hIadj a y hyI).symm (fun h => hcA (h ▸ ha)) hne
  have hf (a : V) (ha : a ∈ A) :
      I a ∩ B = S.filter (fun x => par x = a) := by
    ext x
    simp only [Finset.mem_inter, S, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hb⟩
      have he := hunique x hb a ha (hIadj a x hi)
      exact ⟨⟨hb, by simpa only [he] using hi⟩, he⟩
    · rintro ⟨⟨hb, hi⟩, he⟩
      exact ⟨by simpa only [he] using hi, hb⟩
  have hparent : ∀ a ∈ A, G.indepNeighborsCard a ≤ 1 +
      (S.filter (fun x => par x = a)).card := by
    intro a ha
    have h := Finset.card_sdiff_add_card_inter (I a) B
    have hi := hinner a ha
    rw [hf a ha, hIcard] at h
    omega
  let W (x : V) := if x ∈ B then I x ∩ B else ∅
  have memW (x y : V) : y ∈ W x ↔ x ∈ B ∧ y ∈ I x ∧ y ∈ B := by
    by_cases hx : x ∈ B <;> simp [W,hx]
  have outerInner (x : V) (hx : x ∈ B) : ((I x) \ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have parent (y : V) (hy : y ∈ (I x) \ B) : y = par x := by
      obtain ⟨hi,notB⟩ := mem_sdiff.mp hy
      have edge := hIadj x y hi
      have cases := (layer_partition G c y).1
      rcases cases with eq | h | ho
      · subst y
        exact False.elim (((hB x).mp hx).2 edge.symm)
      · exact (hunique x hx y ((hA y).mpr h) edge.symm).symm
      · exact False.elim (notB ((hB y).mpr ho))
    exact fun y hy z hz => (parent y hy).trans (parent z hz).symm
  have out (x : V) (hx : x ∈ B) : G.indepNeighborsCard x ≤ 1+(W x).card := by
    have h := card_sdiff_add_card_inter (I x) B
    have bound := outerInner x hx
    rw [hIcard x] at h
    simp only [W,if_pos hx]
    omega
  have fiberEq : S.card = ∑ a ∈ A, (S.filter (fun x => par x = a)).card :=
    card_eq_sum_card_fiberwise (fun x hx => hpar x (hS hx))
  have sumA : (∑ a ∈ A, G.indepNeighborsCard a) ≤ A.card + B.card := calc
    _ ≤ ∑ a ∈ A, (1+(S.filter (fun x => par x = a)).card) := sum_le_sum hparent
    _ = A.card + S.card := by
      rw [sum_add_distrib, ← fiberEq]
      simp
    _ ≤ _ := Nat.add_le_add_left (card_le_card hS) _
  have sumB : (∑ x ∈ B, G.indepNeighborsCard x) ≤ B.card + ∑ x, (W x).card := calc
    _ ≤ ∑ x ∈ B, (1+(W x).card) := sum_le_sum out
    _ = B.card + ∑ x ∈ B, (W x).card := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ B)) _
  have hn : Fintype.card V = A.card+1+B.card := calc
    _ = (univ : Finset V).card := by simp
    _ = _ := by rw [hpart, card_union_of_disjoint hdisj, card_insert_of_notMem hcA]
  refine ⟨W,fun x y hy => ?_,fun x => ?_,?_⟩
  · obtain ⟨hx,hi,hy'⟩ := (memW x y).mp hy
    exact ⟨(hB x).mp hx, (hB y).mp hy', hIadj x y hi⟩
  · intro y hy z hz ez
    exact hIind x ((memW x y).mp hy).2.1 ((memW x z).mp hz).2.1 ez
  · rw [Nat.add_mul, hpart, sum_union hdisj, sum_insert hcA] at dense
    omega


end Graph133.OuterFans

namespace Graph133.TriangleHighCenter

open SimpleGraph Finset OMAGraph133RadiusLayers

/-- A center with at least p-1 neighbors cannot support a nonempty outer
subgraph having local independent-neighborhood minimum at least p-3. -/
theorem large_center_indep_degenerate {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (hp : 6 ≤ G.path) (hd : G.path - 1 ≤ Nat.card (G.neighborSet c))
    (U : Finset V) (hU : U.Nonempty) (hout : ∀ v ∈ U, (v ≠ c ∧ ¬ G.Adj c v)) :
    ∃ x ∈ U, ∀ W : Finset V, W ⊆ U → (∀ y ∈ W, G.Adj x y) →
      G.IsIndepSet (W : Set V) → W.card ≤ G.path - 4 := by
  classical
  let PathIn (A : Finset V) (f : ℕ → V) (m : ℕ) : Prop :=
    (∀ i < m, f i ∈ A) ∧
    (∀ i j, i < m → j < m → f i = f j → i = j) ∧
    (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
  let consFun (x : V) (f : ℕ → V) (i : ℕ) : V := Nat.casesOn i x f

  have prepend {A : Finset V} {f : ℕ → V} {m : ℕ} (P : PathIn A f m) {x : V}
      (hx : x ∈ A) (hfront : G.Adj x (f 0)) (fresh : ∀ i < m, x ≠ f i)
      (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
      PathIn A (consFun x f) (m+1) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact hx
      · exact P.1 i (by omega)
    · rintro (_ | i) (_ | j) hi hj he
      · rfl
      · exact False.elim (fresh j (by omega) he)
      · exact False.elim (fresh i (by omega) he.symm)
      · exact congrArg Nat.succ (P.2.1 i j (by omega) (by omega) he)
    · rintro (_ | i) (_ | j) hi hj
      · simp [consFun]
      · change G.Adj x (f j) ↔ 0 + 1 = j.succ ∨ j.succ + 1 = 0
        by_cases hj0 : j = 0
        · simp [hj0, hfront]
        · simp [hj0, clear j (by omega) (by omega)]
      · change G.Adj (f i) x ↔ i.succ + 1 = 0 ∨ 0 + 1 = i.succ
        by_cases hi0 : i = 0
        · simp [hi0, hfront.symm]
        · have hna : ¬ G.Adj (f i) x := fun h => clear i (by omega) (by omega) h.symm
          simp [hi0, hna]
      · change G.Adj (f i) (f j) ↔ _
        rw [P.2.2 i j (by omega) (by omega)]
        omega


  have reverse {A : Finset V} {f : ℕ → V} {m : ℕ} (P : PathIn A f m) :
      PathIn A (fun i => f (m-1-i)) m := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun i hi => P.1 _ (by omega)
    · intro i j hi hj h
      have := P.2.1 (m-1-i) (m-1-j) (by omega) (by omega) h
      omega
    · intro i j hi hj
      rw [P.2.2 _ _ (by omega) (by omega)]
      omega

  have prepend_three {A : Finset V} {f : ℕ → V} {m : ℕ}
      (P : PathIn A f m) {a c b : V} (hca : G.Adj c a) (hbc : G.Adj b c)
      (hba : b ≠ a) (hba' : ¬G.Adj b a) (hfront : G.Adj a (f 0))
      (afresh : ∀ i < m, a ≠ f i) (cfresh : ∀ i < m, c ≠ f i) (bfresh : ∀ i < m, b ≠ f i)
      (aclear : ∀ i, 0 < i → i < m → ¬G.Adj a (f i))
      (cclear : ∀ i < m, ¬G.Adj c (f i)) (bclear : ∀ i < m, ¬G.Adj b (f i)) :
      ∃ q, PathIn univ q (m+3) := by
    have P0 : PathIn univ f m := ⟨fun i _ => mem_univ (f i), P.2.1, P.2.2⟩
    have P1 := prepend P0 (mem_univ a) hfront afresh aclear
    have P2 : PathIn univ (consFun c (consFun a f)) (m+2) := by
      refine prepend (A := (univ : Finset V)) (f := consFun a f) (m := m+1)
        P1 (mem_univ c) hca ?_ ?_
      · rintro (_ | i) hi
        · exact hca.ne
        · exact cfresh _ (by omega)
      · rintro (_ | i) hi him
        · omega
        · exact cclear _ (by omega)
    refine ⟨_, prepend P2 (mem_univ b) hbc ?_ ?_⟩
    · rintro (_ | _ | i) hi
      · exact hbc.ne
      · exact hba
      · exact bfresh _ (by omega)
    · rintro (_ | _ | i) hi him
      · omega
      · exact hba'
      · exact bclear _ (by omega)

  have free_independent_front {A W : Finset V} {f : ℕ → V}
      {m t : ℕ} (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (P : PathIn A f m)
      (hm : 0 < m) (ht : 2 ≤ t) (hm' : m ≤ t+1)
      (hWA : W ⊆ A) (hWadj : ∀ x ∈ W, G.Adj (f 0) x)
      (hWind : G.IsIndepSet (W : Set V)) (hWcard : t ≤ W.card) :
      ∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < m, x ≠ f i) ∧
        (∀ i, 0 < i → i < m → ¬ G.Adj x (f i)) := by
    classical
    by_cases hm1 : m = 1
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
      refine ⟨x,hWA hx,(hWadj x hx).symm,?_,?_⟩
      · intro i hi
        have he : i = 0 := by omega
        simpa only [he] using (hWadj x hx).ne.symm
      · intro i hi him
        omega
    have h01 : G.Adj (f 0) (f 1) := (P.2.2 0 1 hm (by omega)).mpr (by omega)
    let good (x : V) : Prop := x ≠ f 1 ∧ ¬ G.Adj x (f 1)
    let B := W.filter good
    have badsmall : (W.filter (fun x => ¬ good x)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxW,hxB⟩ := mem_filter.mp hx
      obtain ⟨hyW,hyB⟩ := mem_filter.mp hy
      have hx' : x = f 1 ∨ G.Adj x (f 1) := by
        by_contra hn
        exact hxB ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
      have hy' : y = f 1 ∨ G.Adj y (f 1) := by
        by_contra hn
        exact hyB ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
      by_contra hne
      rcases hx' with hxe | hxa <;> rcases hy' with hye | hya
      · exact hne (hxe.trans hye.symm)
      · exact hWind hxW hyW hne (by rw [hxe]; exact hya.symm)
      · exact hWind hxW hyW hne (by rw [hye]; exact hxa)
      · exact hne (common_eq G hC (hWadj x hxW) hxa (hWadj y hyW) hya h01.ne)
    have htotal := card_filter_add_card_filter_not (s := W) good
    have hBcard : t-1 ≤ B.card := by change B.card + _ = _ at htotal; omega
    let I := Ico 3 m
    have free : ∃ x ∈ B, ∀ j ∈ I, ¬G.Adj x (f j) := by
      by_contra! h
      let idx (v : V) := if hv : v ∈ B then (h v hv).choose else 0
      have spec (v : V) (hv : v ∈ B) : idx v ∈ I ∧ G.Adj v (f (idx v)) := by
        simpa [idx, hv] using (h v hv).choose_spec
      have small : B.card ≤ I.card := by
        apply card_le_card_of_injOn idx
        · exact fun v hv => (spec v hv).1
        · intro x hx y hy eq
          have xN := hWadj x (mem_filter.mp hx).1
          have yN := hWadj y (mem_filter.mp hy).1
          have xj := (spec x hx).2
          have yj := (spec y hy).2
          rw [← eq] at yj
          obtain ⟨hj3, hjm⟩ := mem_Ico.mp (spec x hx).1
          exact common_eq G hC xN xj yN yj (fun he => by
            have := P.2.1 0 (idx x) hm hjm he
            omega)
      have icard : I.card = m - 3 := Nat.card_Ico 3 m
      omega
    obtain ⟨x,hx,clear⟩ := free
    obtain ⟨hxW,hx1⟩ := mem_filter.mp hx
    have hx0 := hWadj x hxW
    refine ⟨x,hWA hxW,hx0.symm,?_,?_⟩
    · intro i hi he
      have hadj : G.Adj (f 0) (f i) := he ▸ hx0
      have := (P.2.2 0 i hm hi).mp hadj
      have ii : i = 1 := by omega
      exact hx1.1 (ii ▸ he)
    · intro i hi him hiadj
      by_cases i1 : i = 1
      · subst i
        exact hx1.2 hiadj
      by_cases i2 : i = 2
      · subst i
        have h12 := (P.2.2 1 2 (by omega) him).mpr (by omega)
        exact hx1.1 (common_eq G hC hx0 hiadj h01 h12 (fun he => by
          have := P.2.1 0 2 hm him he
          omega))
      exact clear i (mem_Ico.mpr ⟨by omega,him⟩) hiadj

  have rooted_independent_path {A : Finset V} {t : ℕ}
      (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (ht : 2 ≤ t)
      (degree : ∀ v ∈ A, ∃ W : Finset V, W ⊆ A ∧ (∀ x ∈ W, G.Adj v x) ∧
        G.IsIndepSet (W : Set V) ∧ t ≤ W.card) {y : V} (hy : y ∈ A) :
      ∃ f, PathIn A f (t+2) ∧ f (t+1) = y := by
    have grow (k : ℕ) (hk : k ≤ t+1) : ∃ f, PathIn A f (k+1) ∧ f k = y := by
      induction k with
      | zero =>
        refine ⟨fun _ => y, ⟨fun _ _ => hy, fun i j hi hj _ => by omega, ?_⟩, rfl⟩
        intro i j hi hj
        constructor
        · exact fun h => False.elim (G.irrefl h)
        · intro h
          omega
      | succ k ih =>
        obtain ⟨f,P,hr⟩ := ih (by omega)
        obtain ⟨W,hWA,hWadj,hWind,hWcard⟩ := degree _ (P.1 0 (by omega))
        obtain ⟨x,hx,hxf,fresh,clear⟩ := free_independent_front hC P (by omega) ht hk
          hWA hWadj hWind hWcard
        exact ⟨consFun x f, prepend P hx hxf fresh clear, hr⟩
    exact grow (t+1) (by omega)

  by_contra! bad
  let t := G.path - 4
  have ht : 2 ≤ t := by dsimp [t]; omega
  have minimum (v : V) (hv : v ∈ U) :
      ∃ W : Finset V, W ⊆ U ∧ (∀ x ∈ W, G.Adj v x) ∧
        G.IsIndepSet (W : Set V) ∧ t+1 ≤ W.card := by
    obtain ⟨W,hsub,hadj,hi,hcard⟩ := bad v hv
    exact ⟨W,hsub,hadj,hi,by dsimp [t]; omega⟩
  obtain ⟨y,hy⟩ := hU
  let col (v : V) := if hv : (v ≠ c ∧ ¬ G.Adj c v) then (outer_has_unique_parent G hC hc hv).exists.choose else c
  have parent (v : V) (hv : (v ≠ c ∧ ¬ G.Adj c v)) : (G.Adj c (col v) ∧ G.Adj (col v) v) := by
    simpa [col,hv] using (outer_has_unique_parent G hC hc hv).exists.choose_spec
  have only_parent {v a : V} (hv : (v ≠ c ∧ ¬ G.Adj c v)) (hx : (G.Adj c a ∧ G.Adj a v)) : col v = a :=
    (outer_has_unique_parent G hC hc hv).unique (parent v hv) hx
  let a := col y
  have hca : G.Adj c a := (parent y (hout _ hy)).1
  have hay : G.Adj a y := (parent y (hout _ hy)).2
  let keep (v : V) : Prop := v = y ∨ ¬ G.Adj a v
  let B := U.filter keep
  have hyB : y ∈ B := mem_filter.mpr ⟨hy,Or.inl rfl⟩
  have minB (v : V) (hv : v ∈ B) :
      ∃ W : Finset V, W ⊆ B ∧ (∀ x ∈ W, G.Adj v x) ∧
        G.IsIndepSet (W : Set V) ∧ t ≤ W.card := by
    have hvU : v ∈ U := (mem_filter.mp hv).1
    obtain ⟨W,hsub,hadj,hind,hcard⟩ := minimum v hvU
    let L := W.filter keep
    have loss : (W.filter (fun z => ¬ keep z)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx z hz
      obtain ⟨hxW,hxdel⟩ := mem_filter.mp hx
      obtain ⟨hzW,hzdel⟩ := mem_filter.mp hz
      have hax : G.Adj a x := by by_contra h; exact hxdel (Or.inr h)
      have haz : G.Adj a z := by by_contra h; exact hzdel (Or.inr h)
      exact fixed_fiber_neighbor_unique G hC (hout _ hvU) ⟨hca,hax⟩ ⟨hca,haz⟩
        (hadj x hxW) (hadj z hzW)
    have total := card_filter_add_card_filter_not (s := W) keep
    refine ⟨L,?_,?_,?_,?_⟩
    · intro x hx
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    · intro x hx
      exact hadj x (mem_filter.mp hx).1
    · intro x hx z hz hn hz'
      exact hind (mem_filter.mp hx).1 (mem_filter.mp hz).1 hn hz'
    · change L.card + _ = _ at total
      omega
  obtain ⟨f,Pf,root⟩ := rooted_independent_path hC ht minB hyB
  let k := t+2
  let g (i : ℕ) := f (k-1-i)
  have P : PathIn B g k := reverse Pf
  have gy : g 0 = y := by simpa [g,k] using root
  have og (i : ℕ) (hi : i < k) : ((g i) ≠ c ∧ ¬ G.Adj c (g i)) :=
    hout _ (mem_filter.mp (P.1 i hi)).1
  let S := (range k).image (fun i => col (g i))
  let L := G.neighborFinset c
  have hL (v : V) : v ∈ L ↔ G.Adj c v := G.mem_neighborFinset c v
  have lcard : L.card = Nat.card (G.neighborSet c) := by
    rw [Nat.card_eq_fintype_card]
    exact (G.card_neighborFinset_eq_degree c).trans (G.card_neighborSet_eq_degree c).symm
  have scard : S.card ≤ k := card_image_le.trans (by simp)
  have room : S.card < L.card := by dsimp [k,t] at scard; omega
  have aclear (i : ℕ) (hi : 0 < i) (him : i < k) : ¬ G.Adj a (g i) := by
    rcases (mem_filter.mp (P.1 i him)).2 with he | hn
    · have bad := P.2.1 i 0 him (by omega) (he.trans gy.symm)
      omega
    · exact hn
  have finish {f' : ℕ → V} (P' : PathIn B f' k) {a' b : V}
      (hca' : G.Adj c a') (hcb : G.Adj c b) (hba' : ¬ G.Adj b a')
      (hfront : G.Adj a' (f' 0))
      (aClear : ∀ i, 0 < i → i < k → ¬ G.Adj a' (f' i))
      (bClear : ∀ i < k, ¬ G.Adj b (f' i)) : False := by
    have outer (i : ℕ) (hi : i < k) : ((f' i) ≠ c ∧ ¬ G.Adj c (f' i)) :=
      hout _ (mem_filter.mp (P'.1 i hi)).1
    have afresh (i : ℕ) (hi : i < k) : a' ≠ f' i :=
      fun he => (outer i hi).2 (he ▸ hca')
    have cfresh (i : ℕ) (hi : i < k) : c ≠ f' i := (outer i hi).1.symm
    have bfresh (i : ℕ) (hi : i < k) : b ≠ f' i :=
      fun he => (outer i hi).2 (he ▸ hcb)
    have hba : b ≠ a' := by
      intro eq
      exact bClear 0 (by omega) (eq.symm ▸ hfront)
    obtain ⟨q,Q⟩ := prepend_three P' hca' hcb.symm hba hba' hfront afresh cfresh bfresh
      aClear (fun i hi => (outer i hi).2) bClear
    have hlong := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
      G q (k+3) Q.2.1 Q.2.2
    dsimp [k,t] at hlong
    omega
  have bclear {b : V} (hb : b ∈ L) (hbu : b ∉ S) (i : ℕ) (hi : i < k) :
      ¬ G.Adj b (g i) := by
    intro hadj
    apply hbu
    exact mem_image.mpr ⟨i,mem_range.mpr hi,only_parent (og i hi) ⟨(hL b).mp hb,hadj⟩⟩
  by_cases free : ∃ b ∈ L, b ∉ S ∧ ¬ G.Adj b a
  · obtain ⟨b,hb,hbu,hba⟩ := free
    exact finish P hca ((hL b).mp hb) hba (gy ▸ hay) aclear (bclear hb hbu)
  · obtain ⟨b,hb,hbu⟩ := exists_mem_notMem_of_card_lt_card room
    have matched (z : V) (hz : z ∈ L) (hzS : z ∉ S) : G.Adj z a := by
      by_contra h
      exact free ⟨z,hz,hzS,h⟩
    have hba := matched b hb hbu
    have same (z : V) (hz : z ∈ L) (hzS : z ∉ S) : z = b :=
      common_eq G hC ((hL z).mp hz) (matched z hz hzS) ((hL b).mp hb) hba hca.ne
    have Lsub : L ⊆ insert b S := by
      intro z hz
      by_cases hs : z ∈ S
      · exact mem_insert_of_mem hs
      · exact mem_insert.mpr (Or.inl (same z hz hs))
    have hLC := card_le_card Lsub
    rw [card_insert_of_notMem hbu] at hLC
    have hSk : S.card = k := by dsimp [k,t] at hLC scard ⊢; omega
    have hinj : Set.InjOn (fun i => col (g i)) (↑(range k) : Set ℕ) := by
      apply Finset.card_image_iff.mp
      simpa only [Finset.card_range] using hSk
    let a' := col (g (k-1))
    have hPar' := parent (g (k-1)) (og (k-1) (by omega))
    have ha'a : a' ≠ a := by
      intro eq
      have hh : col (g (k-1)) = col (g 0) := by simpa only [a',gy,a] using eq
      have he := hinj (show k-1 ∈ range k from mem_range.mpr (by omega))
        (show 0 ∈ range k from mem_range.mpr (by omega)) hh
      omega
    have hba' : ¬ G.Adj b a' := by
      intro hb'
      exact ha'a (common_eq G hC hPar'.1 hb'.symm hca hba.symm ((hL b).mp hb).ne)
    let gr (i : ℕ) := g (k-1-i)
    have Pr : PathIn B gr k := reverse P
    have haClear (i : ℕ) (hi : 0 < i) (him : i < k) : ¬ G.Adj a' (gr i) := by
      intro hadj
      have hcol : col (g (k-1-i)) = col (g (k-1)) :=
        only_parent (og _ (by omega)) ⟨hPar'.1,hadj⟩
      have he := hinj (show k-1-i ∈ range k from mem_range.mpr (by omega))
        (show k-1 ∈ range k from mem_range.mpr (by omega)) hcol
      omega
    have haFront : G.Adj a' (gr 0) := by simpa only [gr,Nat.sub_zero] using hPar'.2
    exact finish Pr hPar'.1 ((hL b).mp hb) hba' haFront haClear
      (fun i hi => bclear hb hbu (k-1-i) (by omega))


end Graph133.TriangleHighCenter

namespace Graph133.TriangleMass
open SimpleGraph Finset
variable {V : Type*}

/-- Every finite vertex set has a function giving the maximum local independent
neighborhood witness cardinality at every vertex. -/
theorem exists_local_max (G : SimpleGraph V) (A : Finset V) :
    ∃ lam : V → ℕ, (∀ v : V, (∀ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → W.card ≤ lam v) ∧
      ∃ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) ∧ W.card = lam v) := by
  classical
  have h : ∀ v, ∃ k, (∀ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → W.card ≤ k) ∧
      ∃ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) ∧ W.card = k := by
    intro v
    have hne : (A.powerset.filter (fun W => (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)))).Nonempty := by
      refine ⟨∅, ?_⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.empty_subset _, Finset.empty_subset _, ?_, ?_⟩
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
    obtain ⟨W0, hW0, hmax⟩ := Finset.exists_max_image _ Finset.card hne
    rw [Finset.mem_filter] at hW0
    refine ⟨W0.card, ?_, W0, hW0.2, rfl⟩
    intro W hW
    apply hmax
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hW.1, hW⟩
  choose lam hlam using h
  exact ⟨lam, hlam⟩

/-- Literal exclusion of a square implies the chain form used in the
credited erasure argument. -/
theorem no_square_chain (G : SimpleGraph V) (hC4 : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (a b c d : V) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False :=
  hC4 ⟨a,b,c,d,hab.ne,hac,hda.ne.symm,hbc.ne,hbd,hcd.ne,hab,hbc,hcd,hda⟩

/-- Deleting a vertex lowers total local independent-neighborhood mass by
at most twice its own local maximum. -/
theorem local_max_prune [DecidableEq V] (G : SimpleGraph V) (hC4 : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (A : Finset V) (v : V) (hv : v ∈ A) (lam lam' : V → ℕ)
    (hlam : (∀ v : V, (∀ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → W.card ≤ lam v) ∧
      ∃ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) ∧ W.card = lam v))
    (hlam' : (∀ q : V, (∀ W : Finset V, (W ⊆ (A.erase v) ∧ (∀ y ∈ W, G.Adj q y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → W.card ≤ lam' q) ∧
      ∃ W : Finset V, (W ⊆ (A.erase v) ∧ (∀ y ∈ W, G.Adj q y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) ∧ W.card = lam' q)) :
    ∑ x ∈ A, lam x ≤ (∑ x ∈ A.erase v, lam' x) + 2 * lam v := by
  classical
  have hloss : ∀ x ∈ A.erase v, lam x ≤ lam' x + 1 := by
    intro x hx
    obtain ⟨W, hW, hWc⟩ := (hlam x).2
    have hF : ((W.erase v) ⊆ (A.erase v) ∧ (∀ y ∈ (W.erase v), G.Adj x y) ∧ (∀ y ∈ (W.erase v), ∀ z ∈ (W.erase v), y ≠ z → ¬ G.Adj y z)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hW.1 hy.2⟩
      · intro y hy
        exact hW.2.1 y (Finset.mem_of_mem_erase hy)
      · intro y hy z hz hyz
        exact hW.2.2 y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
    have h1 := (hlam' x).1 _ hF
    have h2 : W.card - 1 ≤ (W.erase v).card := Finset.pred_card_le_card_erase
    omega
  have hkeep : ∀ x W, (W ⊆ A ∧ (∀ y ∈ W, G.Adj x y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → v ∉ W → W.card ≤ lam' x := by
    intro x W hW hvW
    apply (hlam' x).1
    exact ⟨fun y hy => Finset.mem_erase.2 ⟨fun h => hvW (h ▸ hy), hW.1 hy⟩, hW.2.1, hW.2.2⟩
  have hLadj : ∀ x ∈ (A.erase v).filter (fun x => lam' x < lam x), G.Adj v x := by
    intro x hx
    obtain ⟨-, hlt⟩ := Finset.mem_filter.1 hx
    by_contra hnadj
    obtain ⟨W, hW, hWc⟩ := (hlam x).2
    have := hkeep x W hW (fun h => hnadj (hW.2.1 v h).symm)
    omega
  let D := (A.erase v).filter (fun x => lam' x < lam x)
  have hLfan : (D ⊆ A ∧ (∀ y ∈ D, G.Adj v y) ∧ (∀ y ∈ D, ∀ z ∈ D, y ≠ z → ¬ G.Adj y z)) := by
    refine ⟨?_, hLadj, ?_⟩
    · intro x hx
      exact Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).1
    · intro x hx y hy hxy hadj
      obtain ⟨-, hlt⟩ := Finset.mem_filter.1 hx
      have hyA := (Finset.mem_filter.1 hy).1
      have hvx := hLadj x hx
      have hvy := hLadj y hy
      obtain ⟨W, hW, hWc⟩ := (hlam x).2
      by_cases hvW : v ∈ W
      · have hyW : y ∉ W := fun h => hW.2.2 v hvW y h hvy.ne hvy
        have hyW' : y ∉ W.erase v := fun h => hyW (Finset.mem_of_mem_erase h)
        have hF : ((insert y (W.erase v)) ⊆ (A.erase v) ∧ (∀ q ∈ (insert y (W.erase v)), G.Adj x q) ∧ (∀ q ∈ (insert y (W.erase v)), ∀ r ∈ (insert y (W.erase v)), q ≠ r → ¬ G.Adj q r)) := by
          refine ⟨?_, ?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.1 hz with hzy | hz
            · rw [hzy]
              exact hyA
            · rw [Finset.mem_erase] at hz ⊢
              exact ⟨hz.1, hW.1 hz.2⟩
          · intro z hz
            rcases Finset.mem_insert.1 hz with hzy | hz
            · rw [hzy]
              exact hadj
            · exact hW.2.1 z (Finset.mem_of_mem_erase hz)
          · intro z hz z' hz' hne
            rcases Finset.mem_insert.1 hz with hzy | hz <;>
              rcases Finset.mem_insert.1 hz' with hzy' | hz'
            · exact absurd (hzy.trans hzy'.symm) hne
            · rw [hzy]
              intro h
              exact no_square_chain G hC4 x v y z' (hW.2.1 v hvW) hvy h
                (hW.2.1 z' (Finset.mem_of_mem_erase hz')).symm hadj.ne
                (Finset.mem_erase.1 hz').1.symm
            · rw [hzy']
              intro h
              exact no_square_chain G hC4 x v y z (hW.2.1 v hvW) hvy h.symm
                (hW.2.1 z (Finset.mem_of_mem_erase hz)).symm hadj.ne
                (Finset.mem_erase.1 hz).1.symm
            · exact hW.2.2 z (Finset.mem_of_mem_erase hz) z' (Finset.mem_of_mem_erase hz') hne
        have h1 := (hlam' x).1 _ hF
        have h2 : (insert y (W.erase v)).card = (W.erase v).card + 1 :=
          Finset.card_insert_of_notMem hyW'
        have h3 : (W.erase v).card = W.card - 1 := Finset.card_erase_of_mem hvW
        have h4 : 0 < W.card := Finset.card_pos.2 ⟨v, hvW⟩
        omega
      · have := hkeep x W hW hvW
        omega
  have hLcard : D.card ≤ lam v := (hlam v).1 _ hLfan
  have hs : ∑ x ∈ A.erase v, lam x ≤
      (∑ x ∈ A.erase v, lam' x) + D.card := by
    have hpt : ∀ x ∈ A.erase v, lam x ≤ lam' x + (if lam' x < lam x then 1 else 0) := by
      intro x hx
      have := hloss x hx
      split_ifs <;> omega
    calc
      ∑ x ∈ A.erase v, lam x
          ≤ ∑ x ∈ A.erase v, (lam' x + (if lam' x < lam x then 1 else 0)) :=
        Finset.sum_le_sum hpt
      _ = (∑ x ∈ A.erase v, lam' x) +
          (∑ x ∈ A.erase v, (if lam' x < lam x then 1 else 0)) := Finset.sum_add_distrib
      _ = _ := by simp only [D, Finset.card_filter]
  have hsplit : lam v + ∑ x ∈ A.erase v, lam x = ∑ x ∈ A, lam x :=
    Finset.add_sum_erase A lam hv
  omega

/-- Even without the hereditary assumption, each local witness omits its
own vertex, so the sum of witness sizes is at most s(s-1). -/
theorem local_witness_mass_trivial (G : SimpleGraph V) (B : Finset V)
    (W : V → Finset V) (hW : (∀ v ∈ B, (W v ⊆ B ∧ (∀ y ∈ W v, G.Adj v y) ∧
      (∀ y ∈ W v, ∀ z ∈ W v, y ≠ z → ¬ G.Adj y z)))) :
    (∑ v ∈ B, (W v).card) ≤ B.card * (B.card-1) := by
  classical
  have hpt : ∀ v ∈ B, (W v).card ≤ B.card-1 := by
    intro v hv
    have hs : W v ⊆ B.erase v := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((hW v hv).2.1 x hx)).symm, (hW v hv).1 hx⟩
    exact (Finset.card_le_card hs).trans (by rw [Finset.card_erase_of_mem hv])
  calc
    _ ≤ ∑ _v ∈ B, (B.card-1) := Finset.sum_le_sum hpt
    _ = _ := by simp

/-- Sharp finite-size mass bound for all local witnesses under hereditary
local-neighborhood independence at most t. The additive form avoids
natural-number subtraction ambiguity. -/
theorem hereditary_witness_mass_le (G : SimpleGraph V)
    (hC4 : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (B : Finset V) (t : ℕ)
    (hLocal : (∀ U : Finset V, U ⊆ B → U.Nonempty → ∃ v ∈ U,
      ∀ W : Finset V, (W ⊆ U ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → W.card ≤ t)) (hsize : t ≤ B.card)
    (W : V → Finset V) (hW : (∀ v ∈ B, (W v ⊆ B ∧ (∀ y ∈ W v, G.Adj v y) ∧
      (∀ y ∈ W v, ∀ z ∈ W v, y ≠ z → ¬ G.Adj y z)))) :
    (∑ v ∈ B, (W v).card) + t*(t+1) ≤ 2*t*B.card := by
  classical
  have aux : ∀ k (A : Finset V), A.card = k → A ⊆ B → t ≤ k →
      ∀ lam : V → ℕ, (∀ v : V, (∀ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → W.card ≤ lam v) ∧
      ∃ W : Finset V, (W ⊆ A ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) ∧ W.card = lam v) →
      (∑ v ∈ A, lam v) + t*(t+1) ≤ 2*t*k := by
    intro k
    induction k with
    | zero =>
      intro A hA hAB htk lam hMax
      have hA0 := Finset.card_eq_zero.mp hA
      have ht0 : t = 0 := by omega
      simp [hA0,ht0]
    | succ k ih =>
      intro A hA hAB htk lam hMax
      by_cases heq : t = k+1
      · have hpt : ∀ v ∈ A, lam v ≤ A.card-1 := by
          intro v hv
          obtain ⟨S,hS,hCard⟩ := (hMax v).2
          have hsub : S ⊆ A.erase v := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (hS.2.1 x hx)).symm,hS.1 hx⟩
          rw [← hCard]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv])
        have hsum : (∑ v ∈ A, lam v) ≤ A.card*(A.card-1) := by
          calc
            _ ≤ ∑ _v ∈ A, (A.card-1) := Finset.sum_le_sum hpt
            _ = _ := by simp
        rw [hA,← heq] at hsum
        rw [← heq]
        have ht : t-1+1 = t := by omega
        have h1 : t*(t-1)+t = t*t := by
          calc
            t*(t-1)+t = t*(t-1)+t*1 := by simp
            _ = t*((t-1)+1) := (Nat.mul_add _ _ _).symm
            _ = _ := by rw [ht]
        have h2 : t*(t+1) = t*t+t := by ring
        have h3 : 2*t*t = t*t+t*t := by ring
        omega
      · have htk' : t ≤ k := by omega
        have hne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v,hv,hvBound⟩ := hLocal A hAB hne
        obtain ⟨S,hS,hCard⟩ := (hMax v).2
        have hvLam := hvBound S hS
        rw [hCard] at hvLam
        obtain ⟨lam',hMax'⟩ := exists_local_max G (A.erase v)
        have hCard' : (A.erase v).card = k := by rw [Finset.card_erase_of_mem hv,hA]; omega
        have hsub : A.erase v ⊆ B := (Finset.erase_subset _ _).trans hAB
        have hI := ih (A.erase v) hCard' hsub htk' lam' hMax'
        have hP := local_max_prune G hC4 A v hv lam lam' hMax hMax'
        have hstep : 2*t*(k+1) = 2*t*k+2*t := by ring
        rw [hstep]
        omega
  obtain ⟨lam,hMax⟩ := exists_local_max G B
  have hle : (∑ v ∈ B, (W v).card) ≤ ∑ v ∈ B, lam v :=
    Finset.sum_le_sum (fun v hv => (hMax v).1 _ (hW v hv))
  have h := aux B.card B rfl (fun _ h => h) hsize lam hMax
  omega

/-- Strict mass above t times the whole radius-two order plus two implies
a lower bound on the number of outer vertices. -/
theorem hereditary_mass_forces_outer_large (G : SimpleGraph V)
    (hC4 : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (B : Finset V) (d t : ℕ)
    (hLocal : (∀ U : Finset V, U ⊆ B → U.Nonempty → ∃ v ∈ U,
      ∀ W : Finset V, (W ⊆ U ∧ (∀ y ∈ W, G.Adj v y) ∧ (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ¬ G.Adj y z)) → W.card ≤ t))
    (W : V → Finset V) (hW : (∀ v ∈ B, (W v ⊆ B ∧ (∀ y ∈ W v, G.Adj v y) ∧
      (∀ y ∈ W v, ∀ z ∈ W v, y ≠ z → ¬ G.Adj y z))))
    (hdense : t*(1+d+B.card)+2 < ∑ v ∈ B, (W v).card) :
    d+t+3 ≤ B.card := by
  have hsize : t ≤ B.card := by
    by_contra hn
    have h := local_witness_mass_trivial G B W hW
    have hmul : B.card*(B.card-1) ≤ t*B.card := by
      rw [Nat.mul_comm B.card (B.card-1)]
      exact Nat.mul_le_mul_right B.card (by omega)
    have hmul' : t*B.card ≤ t*(1+d+B.card) :=
      Nat.mul_le_mul_left t (by omega)
    omega
  have hm := hereditary_witness_mass_le G hC4 B t hLocal hsize W hW
  by_contra hn
  have hsmall : B.card ≤ d+t+2 := by omega
  have hs := Nat.mul_le_mul_left t hsmall
  have h1 : t*(1+d+B.card)+2 = t+t*d+t*B.card+2 := by ring
  have h2 : t*(d+t+2) = t*d+t*t+2*t := by ring
  have h3 : t*(t+1)=t*t+t := by ring
  have h4 : 2*t*B.card=t*B.card+t*B.card := by ring
  rw [h1] at hdense
  rw [h2] at hs
  rw [h3,h4] at hm
  omega

end Graph133.TriangleMass

namespace Graph133.OuterOrder

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

theorem center_layer_card_count (G : SimpleGraph V) (c : V) :
    Fintype.card V = 1 + Nat.card (G.neighborSet c) +
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
  classical
  let W := (Finset.univ : Finset V).erase c
  have hinner : W.filter (G.Adj c) = G.neighborFinset c := by
    ext x
    simp only [W, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  have hOuter : W.filter (fun x => ¬ G.Adj c x) =
      (Finset.univ : Finset V).filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v) := by
    ext x
    simp [W]
  have hOuterCard : ((Finset.univ : Finset V).filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v)).card =
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := W) (G.Adj c)
  rw [hinner, hOuter, hOuterCard, G.card_neighborFinset_eq_degree,
    ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at h
  have hcW : W.card = Fintype.card V - 1 := by simp [W]
  rw [hcW] at h
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

end Graph133.OuterOrder

end Graph133TriangleBranch

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1_H2_R1

open SimpleGraph Finset

/-- A subdivided bipartite grid with independent endpoints and independent
rows, and at most one cell conflict on each line, contains a long induced
path under the displayed height and width inequalities. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d r b u : ℕ),
    4 ≤ d → 0 < u → u ≤ d → d*(d-1) < u*r → d+u ≤ 2*(b+1) →
    ∀ row : Fin r ↪ V, ∀ col : Fin b ↪ V, ∀ w : (Fin r × Fin b) ↪ V,
      (∀ i i', ¬ G.Adj (row i) (row i')) →
      (∀ j j', ¬ G.Adj (col j) (col j')) →
      (∀ i j, row i ≠ col j) →
      (∀ i i' j, row i ≠ w (i',j)) →
      (∀ j i j', col j ≠ w (i,j')) →
      (∀ i j, ¬ G.Adj (row i) (col j)) →
      (∀ i j i', G.Adj (w (i,j)) (row i') ↔ i = i') →
      (∀ i j j', G.Adj (w (i,j)) (col j') ↔ j = j') →
      (∀ i j j', ¬ G.Adj (w (i,j)) (w (i,j'))) →
      (∀ i j i' j₁ j₂, G.Adj (w (i,j)) (w (i',j₁)) →
        G.Adj (w (i,j)) (w (i',j₂)) → j₁ = j₂) →
      (∀ i j j' i₁ i₂, G.Adj (w (i,j)) (w (i₁,j')) →
        G.Adj (w (i,j)) (w (i₂,j')) → i₁ = i₂) →
      d+2 < G.path

/-- The remaining graphs have only higher-degree centers. At every center,
strict excess is supported by independent neighbor sets entirely in the
outer layer. Here p counts vertices of a longest induced path and n is the
order of the full graph. The total outer witness size exceeds (p-4)n+2. -/
def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : α, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.radius.toNat = 2 → 6 ≤ G.path →
    (∀ c, G.eccent c = G.radius → G.path - 2 ≤ Nat.card (G.neighborSet c)) →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (∀ c, G.eccent c = G.radius →
      G.path-1 ≤ Nat.card (G.neighborSet c) ∧
      Nat.card (G.neighborSet c) + G.path - 1 ≤ Nat.card {x : α // x ≠ c ∧ ¬ G.Adj c x} ∧
      (∀ U : Finset α, U.Nonempty → (∀ v ∈ U, v ≠ c ∧ ¬ G.Adj c v) →
        ∃ x ∈ U, ∀ L : Finset α, L ⊆ U → (∀ y ∈ L, G.Adj x y) →
          G.IsIndepSet (L : Set α) → L.card ≤ G.path-4) ∧
      ∃ W : α → Finset α,
        (∀ x y, y ∈ W x → (x ≠ c ∧ ¬ G.Adj c x) ∧
          (y ≠ c ∧ ¬ G.Adj c y) ∧ G.Adj x y) ∧
        (∀ x, G.IsIndepSet (W x : Set α)) ∧
        (G.path-4)*Fintype.card α + 2 < ∑ x, (W x).card) →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro hgrid hres α _ _ _ G hconn hC h5 h3 hr hp hcen hv hedge
  classical
  have hr' : G.radius = 2 := (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).mp hr
  have atCenter {c : α} (hc : G.eccent c = G.radius) : G.eccent c ≤ 2 := by rw [hc,hr']
  by_cases low : (∑ v, G.indepNeighborsCard v) ≤ (G.path-2)*Fintype.card α
  · have castSum : ((∑ v, G.indepNeighborsCard v : ℕ) : ℝ) ≤
        (((G.path-2)*Fintype.card α : ℕ) : ℝ) := by exact_mod_cast low
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ G.path), Nat.cast_sum] at castSum
    have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
    rw [hr]
    unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
    rw [← le_sub_iff_add_le', div_le_iff₀ hpos]
    exact_mod_cast castSum
  have mass : (G.path-2)*Fintype.card α < ∑ v, G.indepNeighborsCard v := by omega
  apply hres G hconn hC h5 h3 hr hp hcen hv hedge
  intro c hc
  have high : G.path-1 ≤ Nat.card (G.neighborSet c) := by
    by_contra! small
    have minC := hcen c hc
    have eq : Nat.card (G.neighborSet c) = G.path-2 := by omega
    obtain ⟨r,b,u,hu,hud,load,width,row,col,w,rr,cc,_,rc,rw',cw,nc,wr,wc,free,ur,uc⟩ :=
      Graph133TriangleBranch.Graph133.TriangleAssembly.extract_overloaded_grid G c hC (atCenter hc) (G.path-2) eq mass
    have tooLong := hgrid G (G.path-2) r b u (by omega) hu hud load width
      row col w rr cc rc rw' cw nc wr wc free ur uc
    omega
  have degenerate := Graph133TriangleBranch.Graph133.TriangleHighCenter.large_center_indep_degenerate G c hC
    (atCenter hc) hp high
  have gap : G.path-4+2 = G.path-2 := by omega
  obtain ⟨W,hW,hI,weight⟩ := Graph133TriangleBranch.Graph133.OuterFans.localize G c hC
    (atCenter hc) (G.path-4) (by rwa [gap])
  let B := univ.filter (fun x : α => x ≠ c ∧ ¬ G.Adj c x)
  have hB (x : α) : x ∈ B ↔ (x ≠ c ∧ ¬ G.Adj c x) := by simp [B]
  have cardB : B.card = Nat.card {x : α // x ≠ c ∧ ¬ G.Adj c x} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have order := Graph133TriangleBranch.Graph133.OuterOrder.center_layer_card_count G c
  have sumB : (∑ v ∈ B, (W v).card) = ∑ v, (W v).card := by
    apply sum_subset (subset_univ B)
    intro v _ hv
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hv ((hB v).mpr (hW v y hy).1)
  have size := Graph133TriangleBranch.Graph133.TriangleMass.hereditary_mass_forces_outer_large G hC B
    (Nat.card (G.neighborSet c)) (G.path-4) (by
      intro U sub ne
      obtain ⟨x,hx,little⟩ := degenerate U ne (fun z hz => (hB z).mp (sub hz))
      refine ⟨x,hx,?_⟩
      intro L fan
      exact little L fan.1 fan.2.1 (fun y hy z hz hne => fan.2.2 y hy z hz hne))
    W (by
      intro v _
      exact ⟨fun y hy => (hB y).mpr (hW v y hy).2.1,
        fun y hy => (hW v y hy).2.2,fun _ hy _ hz hne => hI v hy hz hne⟩)
    (by rw [sumB,cardB,← order]; exact weight)
  refine ⟨high,?_,degenerate,W,hW,hI,weight⟩
  rw [← cardB]
  omega

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1_H2_R1
