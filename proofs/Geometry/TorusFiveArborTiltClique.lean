import TorusFiveArborTiltTogether
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

variable [Fintype ι]

omit [Fact p.Prime] in
theorem Together.cover (hm:0<m) (A:Together m f V):
    ∃u:ℤ→ℤ,Local m u ∧ V⊆pick m u f univ:=by
  obtain ⟨u,U,E⟩:=A.realize hm
  refine ⟨u,U,?_⟩
  intro i hi
  rw [←E] at hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

/-- Pairwise compatibility alone guarantees a cap in the other factor. -/
theorem clique_cap (hm:0<m) (big:5≤p) (co:(m*n).Coprime p)
    (H:Cap (m*p) (n*p^2) f) (size:Fintype.card ι=2*(m*p))
    (A:Together m f V):safe p (p^2) f V:=by
  obtain ⟨u,U,E⟩:=A.cover hm
  have K:=(fromCap hm co H size).safeEvery hm big (co.of_dvd_left (dvd_mul_right _ _)) U
  exact fun i I j J l L=>K i (E I) j (E J) l (E L)

/-- Inside one low height residue the entire compatible family
    is realized on the prime rectangle by a single ordinary column. -/
theorem clique_column (hm:0<m) (big:5≤p) (co:(m*n).Coprime p)
    (H:Cap (m*p) (n*p^2) f) (size:Fintype.card ι=2*(m*p))
    (A:Together m f V) {z:F} (C:∀i∈V,bottom p f i=z):
    ∃x:ℤ,∀i∈V,∃j:ι,(f j).1 ≡ x [ZMOD m] ∧
      (f i).1 ≡ (f j).1 [ZMOD p] ∧ (f i).2 ≡ (f j).2 [ZMOD ↑(p^2:ℕ)]:=by
  obtain ⟨u,U,E⟩:=A.cover hm
  rcases V.eq_empty_or_nonempty with e|⟨i,hi⟩
  · exact ⟨0,by simp [e]⟩
  have L (j:ι) (hj:j∈V):j∈piece f (pick m u f univ) z:=mem_filter.mpr ⟨E hj,C j hj⟩
  obtain ⟨x,R⟩:=(fromCap hm co H size).matches hm big (co.of_dvd_left (dvd_mul_right _ _))
    U ⟨i,L i hi⟩
  refine ⟨x,?_⟩
  intro j hj
  obtain ⟨l,hl,K⟩:=R j (L j hj)
  exact ⟨l,(mem_filter.mp hl).2,K⟩

#print axioms clique_cap
#print axioms clique_column

end Rigid

end Torus.Projection
