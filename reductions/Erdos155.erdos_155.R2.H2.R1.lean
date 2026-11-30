import OMAReductions.R_Erdos155_erdos_155_R2

/-!
# Shortening Sidon rulers by a fixed offset

The parent of @Oceanswave in PR #86488 reduces Erdős 155 to sets with at least two
marks above N. The k = 2 endpoint argument is known: distinct end gaps cannot both
be one. At k = 3, only two reflected patterns of four endpoint marks survive the
elementary cuts. We use these cuts together with a condition on the sums of pairs
of marks that persists after deleting any single mark.

Fix a circumference M = N + t, where k ≤ t and 16(t+1)^2 ≤ N. If M is missing
from the differences of pair sums of A after one deletion, each pair sum is positive
and at most 2M, so equality modulo M forces ordinary equality. The resulting ruler
is Sidon modulo M. Each remaining mark rules out precisely M-N cyclic shifts. The
pair-count bound on the size of A ensures some shift puts the whole remainder in
[1,N]. Thus every counterexample must realize every such circumference as a four-term
difference after every single deletion. The two residual hypotheses distinguish k = 3
from k ≥ 4, with both end intervals crowded in the latter case.

Erdős stated the fixed-offset question in 1992, page 38, equation (9). For the
classical rotation of cyclic rulers across a gap, see Dimitromanolakis (2002,
section 5.7.1, Property 3 and Lemma 5.11), and Notik (arXiv:2611.22656).
The diameter and distribution estimates of Carter,
O'Bryant and Tao (arXiv:2610.36207) concern a different bound. The existing desk
note 725812 discusses small finite exceptions. GPT-6.2 Sol formalized the endpoint
cuts and finite cyclic rotation. GPT-6.2 Astra developed the interval of four-term
differences and assembled the reduction. Both residual statements remain open.
-/

namespace Erdos155RulerShorteningSupport

open Finset

namespace E155

open Finset

/-- Tagging an ordered pair by the order of its entries distinguishes equal sums. -/
theorem sidon_card_square {L : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 L)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d) :
    A.card*A.card ≤ (2*L+1)*2 := by
  classical
  let f (q : ℕ × ℕ) : ℕ × ℕ := (q.1+q.2, if q.1≤q.2 then 0 else 1)
  have maps : Set.MapsTo f (↑(A ×ˢ A) : Set (ℕ × ℕ)) (↑(range (2*L+1) ×ˢ range 2)) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have xle := (mem_Icc.mp (hA hx)).2
    have yle := (mem_Icc.mp (hA hy)).2
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr (by dsimp [f]; omega)
    · apply mem_range.mpr
      dsimp [f]
      split <;> decide
  have inj : Set.InjOn f (↑(A ×ˢ A) : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have sums : a+b=c+d := congrArg Prod.fst heq
    have tags : (if a≤b then 0 else 1 : ℕ)=(if c≤d then 0 else 1) := congrArg Prod.snd heq
    rcases hs a ha b hb c hc d hd sums with h | h
    · exact Prod.ext h (by omega)
    · apply Prod.ext <;> split at tags <;> split at tags <;> omega
  simpa only [card_product,card_range] using card_le_card_of_injOn f maps inj

/-- The window of circumferences extends a constant times the square root of the span. -/
theorem small_rotation_cost {m N k t : ℕ} (hkt : k ≤ t) (hwindow : 16*(t+1)^2 ≤ N)
    (hcount : m*m ≤ (2*(N+k)+1)*2) : t*m < N := by
  have ht : 2*t+2 ≤ N := by nlinarith [Nat.zero_le (t*t)]
  by_cases big : 8*t ≤ m
  · have mult := Nat.mul_le_mul_right m big
    nlinarith
  · have mult := Nat.mul_le_mul_left t (show m ≤ 8*t by omega)
    nlinarith [Nat.zero_le (t*t)]

/-- Two positive sums at most twice the circumference can coincide modulo it only at one wrap. -/
theorem one_wrap {x y M : ℕ} (hx : 0<x) (hlt : x<y) (hy : y≤2*M)
    (hmod : x%M=y%M) : y=x+M := by
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
  have one : z=1 := by
    by_contra h
    rcases (show z=0 ∨ 2≤z by omega) with h0 | h2
    · subst z
      simp at hz
      omega
    · have := Nat.mul_le_mul_left M h2
      omega
  subst z
  simp at hz
  omega

/-- With one four-sum difference missing, the remaining marks have unique unordered sums modulo M. -/
theorem modular_of_missing_difference {M : ℕ} (S : Finset ℕ) (hS : S ⊆ Icc 1 M)
    (hs : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d → a=c ∨ a=d)
    (hmiss : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a+b=c+d+M) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, (a+b)%M=(c+d)%M → a=c ∨ a=d := by
  intro a ha b hb c hc d hd heq
  have ba := mem_Icc.mp (hS ha)
  have bb := mem_Icc.mp (hS hb)
  have bc := mem_Icc.mp (hS hc)
  have bd := mem_Icc.mp (hS hd)
  rcases lt_trichotomy (a+b) (c+d) with lt | eq | gt
  · exact (hmiss ⟨c,hc,d,hd,a,ha,b,hb,one_wrap (by omega) lt (by omega) heq⟩).elim
  · exact hs a ha b hb c hc d hd eq
  · exact (hmiss ⟨a,ha,b,hb,c,hc,d,hd,one_wrap (by omega) gt (by omega) heq.symm⟩).elim

end E155

namespace E155

/-- Every element forbids at most `M - N` of the `M` cyclic shifts. If the
total number of forbidden shifts is smaller than `M`, some shift retains
every element inside the prescribed interval. Modular Sidonicity survives
that shift, and implies ordinary Sidonicity for the resulting representatives. -/
theorem rotate_into_Icc {N M : ℕ} (S : Finset ℕ) (hM : 0 < M)
    (_hNM : N ≤ M) (hsmall : (M-N)*S.card < M) (hS : S ⊆ Icc 1 M)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      (a+b)%M=(c+d)%M → a=c ∨ a=d) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a+b=c+d → a=c ∨ a=d) ∧
      S.card = B.card := by
  classical
  let _ : NeZero M := ⟨Nat.ne_of_gt hM⟩
  let forbidden : Finset (ZMod M) := ((Ico N M).product S).image
    (fun p => (p.1 : ZMod M) - ((p.2 - 1 : ℕ) : ZMod M))
  have hforbid : forbidden.card < Fintype.card (ZMod M) := by
    rw [ZMod.card]
    calc
      forbidden.card ≤ ((Ico N M).product S).card := card_image_le
      _ = (M-N)*S.card := by simp
      _ < M := hsmall
  obtain ⟨t, ht⟩ : ∃ t : ZMod M, t ∉ forbidden := by
    by_contra! h
    have hsub : (univ : Finset (ZMod M)) ⊆ forbidden := fun a _ => h a
    exact (not_le_of_gt hforbid) (by simpa using card_le_card hsub)
  let f : ℕ → ℕ := fun x => (((x-1 : ℕ) : ZMod M) + t).val + 1
  have hbounds (x : ℕ) (hx : x ∈ S) : f x ∈ Icc 1 N := by
    let y : ℕ := (((x-1 : ℕ) : ZMod M) + t).val
    have hlt : y < M := ZMod.val_lt _
    have hf : f x = y + 1 := rfl
    refine mem_Icc.mpr ⟨by omega, ?_⟩
    by_contra! h
    have hy : y ∈ Ico N M := mem_Ico.mpr ⟨by omega, hlt⟩
    apply ht
    apply mem_image.mpr
    refine ⟨(y,x), mem_product.mpr ⟨hy,hx⟩, ?_⟩
    change (y : ZMod M) - ((x-1 : ℕ) : ZMod M) = t
    rw [show (y : ZMod M) = ((x-1 : ℕ) : ZMod M) + t from
      ZMod.natCast_zmod_val _]
    abel
  have hfcast (x : ℕ) (hx : x ∈ S) : (f x : ZMod M) = (x : ZMod M) + t := by
    have hpos := (mem_Icc.mp (hS hx)).1
    change (((((x-1 : ℕ) : ZMod M) + t).val + 1 : ℕ) : ZMod M) = _
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    have he : ((x-1 : ℕ) : ZMod M) + 1 = (x : ZMod M) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod M)) (Nat.sub_add_cancel hpos)
    calc
      _ = (((x-1 : ℕ) : ZMod M) + 1) + t := by
        simp only [Nat.cast_one]
        abel
      _ = _ := congrArg (fun z : ZMod M => z + t) he
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have ha' := mem_Icc.mp (hS ha)
    have hb' := mem_Icc.mp (hS hb)
    have hma : a - 1 < M := by omega
    have hmb : b - 1 < M := by omega
    have hv : (((a-1 : ℕ) : ZMod M)+t).val = (((b-1 : ℕ) : ZMod M)+t).val := by
      change (((a-1 : ℕ) : ZMod M)+t).val + 1 =
        (((b-1 : ℕ) : ZMod M)+t).val + 1 at hab
      omega
    have hz : ((a-1 : ℕ) : ZMod M) = ((b-1 : ℕ) : ZMod M) :=
      add_right_cancel ((ZMod.val_injective M) hv)
    have hpred : a-1 = b-1 := by
      have hh := congrArg ZMod.val hz
      simpa only [ZMod.val_natCast_of_lt hma, ZMod.val_natCast_of_lt hmb] using hh
    omega
  refine ⟨S.image f, ?_, ?_, (card_image_of_injOn hinj).symm⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact hbounds x hx
  · intro a ha b hb c hc d hd he
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
    have hz : (a' : ZMod M)+t + ((b' : ZMod M)+t) =
        (c' : ZMod M)+t + ((d' : ZMod M)+t) := by
      simpa only [Nat.cast_add, hfcast a' ha', hfcast b' hb', hfcast c' hc', hfcast d' hd']
        using congrArg (fun j : ℕ => (j : ZMod M)) he
    have hz' : ((a'+b' : ℕ) : ZMod M) + (t+t) = ((c'+d' : ℕ) : ZMod M) + (t+t) := by
      calc
        _ = (a' : ZMod M)+t + ((b' : ZMod M)+t) := by push_cast; abel
        _ = (c' : ZMod M)+t + ((d' : ZMod M)+t) := hz
        _ = _ := by push_cast; abel
    have hemod : (a'+b')%M=(c'+d')%M :=
      (ZMod.natCast_eq_natCast_iff' (a'+b') (c'+d') M).mp (add_right_cancel hz')
    rcases hmod a' ha' b' hb' c' hc' d' hd' hemod with h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (congrArg f h)

end E155

namespace E155

open Finset

/-- A cut retaining all but at most one point, followed by a translation. -/
lemma fits_cut {N : ℕ} (A : Finset ℕ) (s : ℕ)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d)
    (hd : (A.filter (fun x => ¬ (s < x ∧ x ≤ N+s))).card ≤ 1) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
      (∀ a∈B,∀ b∈B,∀ c∈B,∀ d∈B,a+b=c+d → a=c ∨ a=d) ∧
      A.card ≤ B.card+1 := by
  classical
  let F := A.filter (fun x => s < x ∧ x ≤ N+s)
  let B := F.image (fun x => x-s)
  have hpart := Finset.card_filter_add_card_filter_not (s:=A) (fun x => s < x ∧ x ≤ N+s)
  have hsize : B.card = F.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy e
    have hx' := (Finset.mem_filter.mp hx).2.1
    have hy' := (Finset.mem_filter.mp hy).2.1
    dsimp at e
    omega
  refine ⟨B,?_ ,?_ ,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have hh := (Finset.mem_filter.mp hu).2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a ha b hb c hc d hδ eq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hδ
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have hw' := Finset.mem_filter.mp hw
    have hz' := Finset.mem_filter.mp hz
    have hsum : u+v=w+z := by omega
    rcases hs u hu'.1 v hv'.1 w hw'.1 z hz'.1 hsum with he | he
    · exact Or.inl (congrArg (fun x : ℕ => x-s) he)
    · exact Or.inr (congrArg (fun x : ℕ => x-s) he)
  · change F.card + (A.filter (fun x => ¬ (s < x ∧ x ≤ N+s))).card = A.card at hpart
    omega

/-- Two disjoint ordered pairs cannot have equal positive differences. -/
lemma endpoint_gap_ne {A : Finset ℕ}
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d)
    {x y z w : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (hxy : x < y) (hyz : y < z) (hzw : z < w) : y-x ≠ w-z := by
  intro h
  have he := hs x hx w hw y hy z hz (by omega)
  omega

lemma shorten_left {N k : ℕ} (A : Finset ℕ)
    (hA : A ⊆ Icc 1 (N+k))
    (hl : (A.filter (fun x => x ≤ k)).card ≤ 1)
    (hs : ∀ a∈A,∀ b∈A,∀ c∈A,∀ d∈A,a+b=c+d → a=c ∨ a=d) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
      (∀ a∈B,∀ b∈B,∀ c∈B,∀ d∈B,a+b=c+d → a=c ∨ a=d) ∧
      A.card ≤ B.card+1 := by
  apply fits_cut A k hs
  refine le_trans (Finset.card_le_card ?_) hl
  intro x hx
  obtain ⟨hxA,hxout⟩ := Finset.mem_filter.mp hx
  have hxb := Finset.mem_Icc.mp (hA hxA)
  exact Finset.mem_filter.mpr ⟨hxA,by omega⟩

/-- The only short-cut obstructions are the two reflected endpoint patterns. -/
theorem small_shift_shapes {N k : ℕ} (A : Finset ℕ)
    (hN : 8 ≤ N) (hk : 1 ≤ k) (hk3 : k ≤ 3) (hA : A ⊆ Icc 1 (N+k))
    (ht : 2 ≤ (A.filter (fun x=>N<x)).card)
    (hs : ∀ a∈A,∀ b∈A,∀ c∈A,∀ d∈A,a+b=c+d → a=c ∨ a=d) :
    (∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
      (∀ a∈B,∀ b∈B,∀ c∈B,∀ d∈B,a+b=c+d → a=c ∨ a=d) ∧
      A.card ≤ B.card+1) ∨
    (k=3 ∧ ((1∈A ∧ 2∈A ∧ N+1∈A ∧ N+3∈A) ∨
      (1∈A ∧ 3∈A ∧ N+2∈A ∧ N+3∈A))) := by
  classical
  by_cases hl : (A.filter (fun x => x ≤ k)).card ≤ 1
  · exact Or.inl (shorten_left A hA hl hs)
  have pair_of_count (S : Finset ℕ) (h : 1 < S.card) :
      ∃ x ∈ S, ∃ y ∈ S, x < y := by
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
    rcases lt_or_gt_of_ne ne with xy | yx
    · exact ⟨x,hx,y,hy,xy⟩
    · exact ⟨y,hy,x,hx,yx⟩
  obtain ⟨a,ha,b,hb,hab⟩ := pair_of_count (A.filter (fun x => x ≤ k)) (by omega)
  obtain ⟨c,hc,d,hd,hcd⟩ := pair_of_count (A.filter (fun x => N < x)) (by omega)
  obtain ⟨haA,haK⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbA,hbK⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcA,hcN⟩ := Finset.mem_filter.mp hc
  obtain ⟨hdA,hdN⟩ := Finset.mem_filter.mp hd
  have haB := Finset.mem_Icc.mp (hA haA)
  have hbB := Finset.mem_Icc.mp (hA hbA)
  have hcB := Finset.mem_Icc.mp (hA hcA)
  have hdB := Finset.mem_Icc.mp (hA hdA)
  have gap := endpoint_gap_ne hs haA hbA hcA hdA hab (by omega) hcd
  have hkEq : k=3 := by omega
  have hlCases : (a=1 ∧ b=2) ∨ (a=1 ∧ b=3) ∨ (a=2 ∧ b=3) := by omega
  have hrCases : (c=N+1 ∧ d=N+2) ∨ (c=N+1 ∧ d=N+3) ∨ (c=N+2 ∧ d=N+3) := by omega
  rcases hlCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hr : c=N+1 ∧ d=N+3 := by omega
    rw [hr.1] at hcA
    rw [hr.2] at hdA
    exact Or.inr ⟨hkEq,Or.inl ⟨haA,hbA,hcA,hdA⟩⟩
  · have hr : (c=N+1 ∧ d=N+2) ∨ (c=N+2 ∧ d=N+3) := by omega
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · left
      apply fits_cut A 2 hs
      have hno2 : 2 ∉ A := fun h =>
        endpoint_gap_ne hs haA h hcA hdA (by omega) (by omega) (by omega) (by omega)
      have hno3 : N+3 ∉ A := fun h =>
        endpoint_gap_ne hs haA hbA hcA h (by omega) (by omega) (by omega) (by omega)
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hval (u : ℕ) (hu : u ∈ A.filter (fun x => ¬ (2 < x ∧ x ≤ N+2))) : u=1 := by
        obtain ⟨huA,huout⟩ := Finset.mem_filter.mp hu
        have huB := Finset.mem_Icc.mp (hA huA)
        have hu2 : u ≠ 2 := fun e => hno2 (e ▸ huA)
        have hu3 : u ≠ N+3 := fun e => hno3 (e ▸ huA)
        omega
      exact (hval x hx).trans (hval y hy).symm
    · exact Or.inr ⟨hkEq,Or.inr ⟨haA,hbA,hcA,hdA⟩⟩
  · have hr : c=N+1 ∧ d=N+3 := by omega
    rw [hr.1] at hcA
    rw [hr.2] at hdA
    left
    apply fits_cut A 1 hs
    have hno1 : 1 ∉ A := fun h =>
      endpoint_gap_ne hs h hbA hcA hdA (by omega) (by omega) (by omega) (by omega)
    have hno2 : N+2 ∉ A := fun h =>
      endpoint_gap_ne hs haA hbA hcA h (by omega) (by omega) (by omega) (by omega)
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hval (u : ℕ) (hu : u ∈ A.filter (fun x => ¬ (1 < x ∧ x ≤ N+1))) : u=N+3 := by
      obtain ⟨huA,huout⟩ := Finset.mem_filter.mp hu
      have huB := Finset.mem_Icc.mp (hA huA)
      have hu1 : u ≠ 1 := fun e => hno1 (e ▸ huA)
      have hu2 : u ≠ N+2 := fun e => hno2 (e ▸ huA)
      omega
    exact (hval x hx).trans (hval y hy).symm

end E155

namespace E155

open Finset

/-- If one circumference is missing after deleting a mark, a cyclic translation fits the rest. -/
theorem fit_of_missing {N k t : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 (N+k))
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d)
    (hkt : k≤t) (hwindow : 16*(t+1)^2≤N) (x : ℕ) (hx : x ∈ A)
    (hmiss : ¬ ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, ∃ c ∈ A.erase x, ∃ d ∈ A.erase x,
      a+b=c+d+(N+t)) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a+b=c+d → a=c ∨ a=d) ∧ A.card ≤ B.card+1 := by
  have hpos : 0<N+t := by nlinarith [Nat.zero_le (t*t)]
  have bounded : A.erase x ⊆ Icc 1 (N+t) := by
    intro a ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hA (mem_of_mem_erase ha))
    exact mem_Icc.mpr ⟨lo, by omega⟩
  have old := sidon_card_square A hA hs
  have count := small_rotation_cost hkt hwindow old
  have eraseCost := Nat.mul_le_mul_left t (card_erase_le (s := A) (a := x))
  have cost : (N+t-N)*(A.erase x).card < N+t := by
    rw [Nat.add_sub_cancel_left]
    omega
  have cyclic := modular_of_missing_difference (A.erase x) bounded
    (fun a ha b hb c hc d hd => hs a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      c (mem_of_mem_erase hc) d (mem_of_mem_erase hd)) hmiss
  obtain ⟨B,hB,hBS,hcard⟩ := rotate_into_Icc (A.erase x) hpos (by omega) cost bounded cyclic
  have card := card_erase_add_one hx
  exact ⟨B,hB,hBS,by omega⟩

end E155

end Erdos155RulerShorteningSupport

namespace OMA.R_Erdos155_erdos_155_R2_H2_R1

open Finset Erdos155RulerShorteningSupport.E155

/-- The offset-three obstruction with both pairs of endpoint marks fixed up to reflection. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Icc 1 (N+3) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d) →
    ((1∈A ∧ 2∈A ∧ N+1∈A ∧ N+3∈A) ∨ (1∈A ∧ 3∈A ∧ N+2∈A ∧ N+3∈A)) →
    (∀ t : ℕ, 3≤t → 16*(t+1)^2≤N → ∀ x ∈ A,
      ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, ∃ c ∈ A.erase x, ∃ d ∈ A.erase x, a+b=c+d+(N+t)) →
    ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a+b=c+d → a=c ∨ a=d) ∧ A.card≤B.card+1

/-- Larger offsets with crowded endpoints and an interval of differences surviving each deletion. -/
def H2 : Prop :=
  ∀ k : ℕ, 4≤k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Icc 1 (N+k) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d) →
    2≤(A.filter fun x => N<x).card → 2≤(A.filter fun x => x≤k).card →
    (∀ t : ℕ, k≤t → 16*(t+1)^2≤N → ∀ x ∈ A,
      ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, ∃ c ∈ A.erase x, ∃ d ∈ A.erase x, a+b=c+d+(N+t)) →
    ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a+b=c+d → a=c ∨ a=d) ∧ A.card≤B.card+1

theorem main (h₁ : H1) (h₂ : H2) : OMA.R_Erdos155_erdos_155_R2.H2 := by
  classical
  intro k hk
  obtain ⟨n₁,smallCase⟩ := h₁
  by_cases big : 4≤k
  · obtain ⟨n₂,bigCase⟩ := h₂ k big
    refine ⟨max n₂ (16*(k+1)^2),?_⟩
    intro N hN A hA tail hs
    by_contra failed
    have left : 2≤(A.filter fun x => x≤k).card := by
      by_contra sparse
      exact failed (shorten_left A hA (by omega) hs)
    apply failed (bigCase N (le_trans (le_max_left ..) hN) A hA hs tail left ?_)
    intro t ht win x hx
    by_contra missing
    exact failed (fit_of_missing A hA hs ht win x hx missing)
  · refine ⟨max n₁ 256,?_⟩
    intro N hN A hA tail hs
    obtain fits | ⟨rfl,shape⟩ := small_shift_shapes A (by omega) hk (by omega) hA tail hs
    · exact fits
    · by_contra failed
      apply failed (smallCase N (le_trans (le_max_left ..) hN) A hA hs shape ?_)
      intro t ht win x hx
      by_contra missing
      exact failed (fit_of_missing A hA hs ht win x hx missing)

end OMA.R_Erdos155_erdos_155_R2_H2_R1
