import TorusFiveBridgeCost
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable (h : Board q p f)

omit [Fintype I] in
theorem slope {i j : I} (ne : low q (f i)≠low q (f j)) :
    ∃ t:Q, shear t (f i)=shear t (f j) := by
  let t := (col q (f i)-col q (f j))/(low q (f i)-low q (f j))
  have g : t*(low q (f i)-low q (f j))=col q (f i)-col q (f j) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  exact ⟨t,by unfold shear;linear_combination -g⟩

include h in
theorem Board.fixed {i j:I} (e : xy p (f i)=xy p (f j)) :
    low q (f i)=low q (f j) := by
  by_contra n
  obtain ⟨t,m⟩ := slope n
  have eq := (h.spectrum t (shear t (f j))).2.2.2
    (show i∈slice f t (shear t (f j)) by simp [slice,m])
    (show j∈slice f t (shear t (f j)) by simp [slice]) e
  exact n (by rw [eq])

noncomputable def common (p : ℕ) (f : I→Point) (t c : Q) :=
  (slice f t c).filter fun i => xy p (f i)∈oval p f (0:Q) 0

include h in
theorem Board.cross (t c:Q) {i:I} (hi : shear t (f i)=c)
    (out : xy p (f i)∉oval p f (0:Q) 0) : (common p f t c).card≤4 := by
  obtain ⟨_,ha,ca,_⟩ := h.spectrum 0 0
  obtain ⟨_,hb,cb,ib⟩ := h.spectrum t c
  have le : (common p f t c).card ≤ (oval p f (0:Q) 0 ∩ oval p f t c).card := by
    have inj : Set.InjOn (fun i => xy p (f i)) ↑(common p f t c) :=
      ib.mono (show (↑(common p f t c):Set I)⊆↑(slice f t c) from
        fun _ hv => (mem_filter.mp hv).1)
    rw [←card_image_iff.mpr inj]
    apply card_le_card
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨(mem_filter.mp hk).2,mem_image_of_mem _ (mem_filter.mp hk).1⟩
  have odd := h.odd.trans h.lt
  have b := overlap (Tree.prime p) odd _ _ ha hb ca cb.le (by omega)
    (fun s => out (s (mem_image_of_mem _ (show i∈slice f t c by simp [slice,hi]))))
  omega

#print axioms Board.fixed
#print axioms Board.cross
end Torus.Bridge
