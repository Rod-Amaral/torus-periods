import TorusFiveArborAheadBack
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

theorem Multi.support_power [Fact q.Prime] (ha:0<a) (h:Multi (q^a) (q^k) p d f)
    (wide:Enough (q^a) a p d) {x:Q} (A:Anchor S) (B:scene p f x⊆S) (c:Q):
    scene p f c⊆S:=by
  by_contra no
  obtain ⟨V,w⟩ := h.find_anchor A no
  obtain ⟨y,hy,ext⟩ := not_subset.mp no
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have same := w.reset ha h (x:=x) B wide ext k
  have upper : V.card≤p+1 := by
    refine (h.section V ?_).1
    intro i hi l hl u hu
    exact ⟨(f l).1-(f i).1,(f u).1-(f i).1,1,0,by simp,
      by simpa using (same l hl i hi).sub_right (f i).2,
      by simp,by simpa using (same u hu i hi).sub_right (f i).2⟩
  have L:=w.count
  have K:=wide 0 ha
  rw [budget] at K
  have Y:2≤q^a:=(Tree.prime q).two_le.trans (Nat.le_self_pow ha.ne' _)
  have :=Nat.mul_le_mul_right (p+1) Y
  omega
end Torus.Near
