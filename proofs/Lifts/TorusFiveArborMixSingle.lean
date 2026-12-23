import TorusFiveArborMixError
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

def start (D:Curve p) (T:Finset F) (v:F):Finset F:=
  univ.filter (fun y=>flip D v y∈T)

theorem restore (N:delta D v≠0) (T:Finset F):
    (start D T v).image (flip D v)=T:=by
  ext w
  constructor
  · intro W
    obtain ⟨y,I,rfl⟩:=mem_image.mp W
    exact (mem_filter.mp I).2
  exact fun W=>mem_image.mpr ⟨flip D v w,mem_filter.mpr ⟨mem_univ _,by rwa [flip_twice N]⟩,
    flip_twice N _⟩

theorem bad (A:(exceptions D).card≤2) (T:Finset F) (v:F):
    (start D T v \ good D T v).card≤3:=by
  have B:start D T v \ good D T v⊆insert v (exceptions D):=by
    intro x X
    obtain ⟨I,J⟩:=mem_sdiff.mp X
    by_cases C:x=v
    · exact mem_insert.mpr (Or.inl C)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
    exact by_contra fun G=>J (mem_filter.mpr ⟨mem_univ _,⟨G,Ne.symm C⟩,(mem_filter.mp I).2⟩)
  exact (card_le_card B).trans ((card_insert_le _ _).trans (by omega))

theorem single (U:∀x,|f x|≤p) (A:(exceptions D).card≤2) (L:∀z∈T,delta D z≠0)
    (I:v∈T):
    ∑w∈T,pair D f v w≤(∑y∈good D T v,reduced D f y v)+4*(p:ℤ)^2*T.card+3*norm f:=by
  have N:=L v I
  have B:good D T v⊆start D T v:=fun _ K=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp K).2.2⟩
  have E:∑w∈T,pair D f v w=∑y∈start D T v,pair D f v (flip D v y):=by
    conv=>lhs;rw [←restore N T,sum_image (flip_inj N).injOn]
  rw [E,←sum_sdiff B,add_comm]
  apply add_le_add
  · apply (sum_le_sum (s:=good D T v) (fun y K=>error U N
      (show v≠y from (mem_filter.mp K).2.1.2))).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (4*(p:ℤ)^2)]
    have C:(good D T v).card≤T.card:=(card_le_card B).trans_eq (by
      rw [←card_image_of_injective _ (flip_inj N),restore N])
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast C) (by positivity))
  apply (sum_le_sum (s:=start D T v \ good D T v) (fun y K=>trivial N
    (L _ (mem_filter.mp (mem_sdiff.mp K).1).2) f)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bad A T v) (pos f)

#print axioms single

end
end Torus.Mirror.Spin.Mixing
