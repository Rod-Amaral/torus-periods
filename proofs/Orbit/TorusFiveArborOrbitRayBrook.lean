import TorusFiveArborOrbitRayRivuletTriple
import TorusFiveArborOrbitRayRainFrame
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


def conj (f g:G q):G q:=f*g*f⁻¹
def moved (B:Finset (G q)) (f:G q):Finset (G q):=B.image (conj f)
def stay (B:Finset (G q)) (p:Pt q):Finset (G q):=
  (B^2).filter (fun g=>act g p=p)

structure Strong (B:Finset (G q)) (K:ℕ):Prop where
  big:16≤K
  huge:K^30000<q
  one:(1:G q)∈B
  inv:∀g∈B,g⁻¹∈B
  size:q^2≤K^42*B.card
  move:∀p,∃g∈B,act g p≠p
  upper:∀k:ℕ,(B^k).card≤K^(65*k)*q^2

theorem conj_act (f g:G q) (p:Pt q):act (conj f g) (act f p)=act f (act g p):=by
  simp [conj,act_mul]

theorem conj_inj (f:G q):Function.Injective (conj f):=by
  intro g h E
  exact mul_left_cancel (mul_right_cancel E)

theorem conj_inv (f g:G q):(conj f g)⁻¹=conj f g⁻¹:=by
  unfold conj
  group

theorem moved_card (B:Finset (G q)) (f:G q):(moved B f).card=B.card:=
  card_image_of_injective B (conj_inj f)

theorem moved_pow (B:Finset (G q)) (f:G q) (k:ℕ):
    (moved B f)^k=moved (B^k) f:=by
  induction k with
  | zero=>simp [moved,conj];rfl
  | succ k ih=>
    rw [pow_succ,pow_succ,ih]
    ext g
    constructor
    · intro I
      obtain ⟨u,U,v,V,rfl⟩:=mem_mul.mp I
      obtain ⟨a,A,rfl⟩:=mem_image.mp U
      obtain ⟨b,C,rfl⟩:=mem_image.mp V
      exact mem_image.mpr ⟨a*b,mem_mul.mpr ⟨a,A,b,C,rfl⟩,by unfold conj;group⟩
    intro I
    obtain ⟨u,U,rfl⟩:=mem_image.mp I
    obtain ⟨a,A,b,C,rfl⟩:=mem_mul.mp U
    exact mem_mul.mpr ⟨_,mem_image_of_mem (conj f) A,_,mem_image_of_mem (conj f) C,
      by unfold conj;group⟩

theorem Strong.recenter (L:Strong B K) (f:G q):Strong (moved B f) K:=by
  refine ⟨L.big,L.huge,?_,?_,by rw [moved_card];exact L.size,?_,?_⟩
  · exact mem_image.mpr ⟨1,L.one,by simp [conj]⟩
  · intro g I
    obtain ⟨h,J,rfl⟩:=mem_image.mp I
    exact mem_image.mpr ⟨h⁻¹,L.inv h J,(conj_inv _ _).symm⟩
  · intro p
    obtain ⟨g,I,E⟩:=L.move (act f⁻¹ p)
    refine ⟨_,mem_image_of_mem (conj f) I,?_⟩
    have H:=(inj f).ne E
    rwa [cancel',←show act (conj f g) p=act f (act g (act f⁻¹ p)) by rfl] at H
  intro k
  rw [moved_pow,moved_card]
  exact L.upper k

end
end Torus.Duplex.Ridge.Brook
