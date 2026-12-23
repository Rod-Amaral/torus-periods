import TorusFiveWaveCensus
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable (h:Board q p f) (x:ZMod q)

noncomputable def meetingAt (x:Q) (p : ℕ) (f : I→Point) (t c : Q) :=
  (slice f t c).filter fun i => xy p (f i)∈oval p f (0:Q) x

include h in
theorem Board.overlap_at (t c:Q) {i:I} (hi : shear t (f i)=c)
    (out : xy p (f i)∉oval p f (0:Q) x) : (meetingAt x p f t c).card≤4 := by
  obtain ⟨_,ha,ca,_⟩ := h.spectrum 0 x
  obtain ⟨_,hb,cb,ib⟩ := h.spectrum t c
  have le : (meetingAt x p f t c).card ≤ (oval p f (0:Q) x ∩ oval p f t c).card := by
    have inj : Set.InjOn (fun i => xy p (f i)) ↑(meetingAt x p f t c) :=
      ib.mono (show (↑(meetingAt x p f t c):Set I)⊆↑(slice f t c) from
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


include h

theorem Board.out_at : ∃ i:I, xy p (f i)∉oval p f (0:Q) x := by
  by_contra! same
  have eq : oval p f (0:Q) 0=oval p f (0:Q) x := by
    refine eq_of_subset_of_card_le ?_ (by rw [(h.spectrum 0 0).2.2.1,(h.spectrum 0 x).2.2.1])
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact same i
  obtain ⟨i,hi⟩ := h.outside
  exact hi (by rw [eq]; exact same i)

theorem Board.moment_at (b:Test q p) :
    (univ.filter fun i => xy p (f i)∈oval p f (0:Q) x).card ≤ 8*q := by
  obtain ⟨j,hj⟩ := h.out_at x
  let T (t:Q) := meetingAt x p f t (shear t (f j))
  have sub : (univ.filter fun i => xy p (f i)∈oval p f (0:Q) x) ⊆
      stripe f (low q (f j)) ∪ univ.biUnion T := by
    intro i hi
    by_cases v : low q (f i)=low q (f j)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v⟩)
    obtain ⟨t,ht⟩ := slope v
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,(mem_filter.mp hi).2⟩⟩)
  have size : (univ.biUnion T).card≤4*q := by
    refine card_biUnion_le.trans ?_
    have s : ∑ t, (T t).card ≤ ∑ _t:Q, 4 :=
      sum_le_sum fun t _ => h.overlap_at x t _ rfl hj
    simpa [ZMod.card,mul_comm] using s
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (h.strip_bound b _) size).trans (by omega)))

#print axioms Board.moment_at
end Torus.Bridge
