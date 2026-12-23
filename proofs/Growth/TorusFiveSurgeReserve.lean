import TorusFiveSurgeSeed
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

def Stock (H u Y k:ℕ) (S:Finset ℕ) : Prop :=
  (∀ q∈S,q.Prime ∧ q≤Y ∧ 16*H<q) ∧
  ∀ W:ℕ,Y≤W → (u*H+k)*W≤(16*H)*mass S W

theorem stock (ph:0<H) (pu:0<u) (eq:Y=(16*H)^(32^u)) :
    ∃ S:Finset ℕ, Stock H u Y H S:=by
  obtain ⟨S,pr,more⟩:=many (D:=16*H) (by omega) eq.ge
  refine ⟨S,fun q h=>⟨(pr q h).1,(pr q h).2.2.trans_eq eq.symm,(pr q h).2.1⟩,?_⟩
  intro W y
  have pos:0<Y:=by rw [eq];positivity
  have sub:S⊆upto W := fun q h=>mem_upto.mpr
    ⟨(pr q h).1.pos,(pr q h).2.2.trans (eq.ge.trans y)⟩
  have cmp:=scale sub Y
  have v:u*W≤8*mass S W:=by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [cmp,Nat.mul_le_mul_right W more]
  have opt:H≤u*H:=Nat.le_mul_of_pos_left H pu
  calc
    _ ≤ (2*(u*H))*W:=Nat.mul_le_mul_right _ (by omega)
    _ = 2*H*(u*W):=by ring
    _ ≤ 2*H*(8*mass S W):=Nat.mul_le_mul_left _ v
    _ = _:=by ring

theorem Stock.drop (z:Stock H u Y (k+1) S) (mem:q∈S) :
    Stock H u Y k (S.erase q):=by
  refine ⟨fun _ h=>z.1 _ (mem_of_mem_erase h),?_⟩
  intro W le
  have e:mass (S.erase q) W+W/q=mass S W:=sum_erase_add _ (fun x=>W/x) mem
  have c:16*H*(W/q)≤W:=(Nat.mul_le_mul_right _ (z.1 _ mem).2.2.le).trans (Nat.mul_div_le _ _)
  have w:=z.2 W le
  rw [←e,mul_add,←add_assoc,add_mul _ 1,one_mul] at w
  omega

theorem Stock.supply (ph:0<H) (z:Stock H u Y k S) (le:Y≤X) : u*X≤16*mass S X:=by
  apply Nat.le_of_mul_le_mul_left _ ph
  calc
    _ = u*H*X:=by ring
    _ ≤ (u*H+k)*X:=Nat.mul_le_mul_right _ (by omega)
    _ ≤ _:=by rw [←mul_assoc H, mul_comm H 16];exact z.2 _ le

end Torus.Distribution.Surge
