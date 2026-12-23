import TorusFiveArborPlusExample
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [NeZero m]
theorem Multi.enough_after (h:Multi m n p d f) (E:Finset (XY p)) (c:M)
    (bound:E.card≤2*(3*d+5)) :
    p+1≤(part (univ.filter fun i => projection p f i∉E) (base m f) c).card+loss d := by
  let T := part (univ.filter fun i => projection p f i∉E) (base m f) c
  have sub : scene p f c ⊆ T.image (projection p f) ∪ E := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    by_cases v:projection p f i∈E
    · exact mem_union_right _ v
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_part.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,v⟩,(mem_part.mp hi).2⟩,rfl⟩)
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le bound))
  obtain ⟨_,u,v⟩ := h.rows c
  change p+1≤T.card+loss d
  unfold loss
  omega

theorem Multi.slim_inter (h:Multi m n p d f) (a:Anchor S)
    {c:M} (ext:¬scene p f c⊆S) :
    (S∩scene p f c).card≤2*d+4 := by
  obtain ⟨b,t,v⟩ := h.rows c
  have := h.enough
  have w := (h.column c).1
  have H := a.overlap h.odd
    b (by omega) (by omega) ext
  omega

theorem Multi.find_anchor (h:Multi m n p d f) (a:Anchor S)
    {c:M} (ext:¬scene p f c⊆S) :
    ∃ V:Finset I, AnchorCore m p d f S V := by
  let X := scene p f c \ S
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp ext
  have xX : x∈X := mem_sdiff.mpr ⟨hx,out⟩
  let E := exempt S X x
  let U := univ.filter fun i => projection p f i∉E
  have eX : Arc X := by
    intro w hw y hy z hz
    exact (h.rows c).1 w (mem_sdiff.mp hw).1 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1
  have cnt : E.card ≤ 2*(3*d+5) := by
    have r := card_sdiff_add_card_inter (scene p f c) S
    rw [inter_comm] at r
    have g := h.slim_inter a ext
    obtain ⟨_,u,v⟩ := h.rows c
    apply (few_exempt a.arc eX xX).trans
    unfold X
    omega
  refine ⟨U,a,fun z => h.enough_after E z cnt,?_,?_⟩
  · intro i n
    exact mem_filter.mpr ⟨mem_univ _,fun z => n (mem_filter.mp z).1⟩
  intro i hi y
  have n : dir x (projection p f i) ∉ free_rays x X :=
    fun m => (mem_filter.mp hi).2 (mem_filter.mpr ⟨y,m⟩)
  have ex : dir x (projection p f i) ∈ (X.erase x).image (dir x) :=
    Classical.byContradiction fun m => n (mem_sdiff.mpr ⟨mem_univ _,m⟩)
  obtain ⟨z,hz,eq⟩ := mem_image.mp ex
  obtain ⟨ne,mem⟩ := mem_erase.mp hz
  obtain ⟨mz,oz⟩ := mem_sdiff.mp mem
  have t : det x z (projection p f i)=0 := by rw [det_ev,eq,ev_van,mul_zero]
  obtain ⟨j,hj,hjx⟩ := mem_image.mp hx
  obtain ⟨l,hl,hlz⟩ := mem_image.mp mz
  refine ⟨j,l,?_,(mem_part.mp hj).2.trans (mem_part.mp hl).2.symm,
    hjx.symm ▸ out,hlz.symm ▸ oz,?_⟩
  · rintro rfl
    exact ne (hlz.symm.trans hjx)
  rwa [hjx,hlz]

omit [Fact p.Prime] in
theorem AnchorCore.count (w:AnchorCore m p d f S V) : m*(p+1)≤V.card+m*loss d := by
  have t := sum_le_sum (s:=univ) (fun c _ => w.big c)
  rw [sum_const,sum_add_distrib,total,sum_const,card_univ,ZMod.card,smul_eq_mul,smul_eq_mul] at t
  exact t

end Torus.Near
