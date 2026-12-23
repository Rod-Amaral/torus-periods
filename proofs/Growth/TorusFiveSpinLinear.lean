import TorusFiveSpinLarge
namespace Torus.Mirror
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

def lin (a b x:F) := a*x+b
def link (r s t u x:F) := r/s*(x-u)+t

theorem lin_inj {a:F} (ne:a≠0) (b:F):Function.Injective (lin a b) :=
  fun _ _ e=>mul_left_cancel₀ ne (add_right_cancel e)

theorem link_inj {a b:F} (ha:a≠0) (hb:b≠0) (t u:F) :
    Function.Injective (link a b t u) :=
  fun x y e=>by simpa using (show x-u=y-u from mul_left_cancel₀ (div_ne_zero ha hb) (add_right_cancel e))

theorem link_loss {a b r s:F} (hb:b≠0) (j:Function.Injective f)
    (A:loss S (lin a r ∘ f)≤e) (B:loss S (lin b s ∘ f)≤e) :
    loss S (link a b r s) ≤ 2*e := by
  have eq (x:F) : link a b r s ((lin b s ∘ f) x)=(lin a r ∘ f) x := by
    simp only [Function.comp_apply,link,lin,add_sub_cancel_right]
    rw [←mul_assoc,div_mul_cancel₀ _ hb]
  exact (compare S ((lin_inj hb s).comp j) eq).trans (by omega)

theorem comm_loss {a b c r s t:F} (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (A:loss S (link a b r s)≤2*e) (B:loss S (link c b t s)≤2*e) :
    cost S ((a/b-1)*(t-s)-(c/b-1)*(r-s))≤8*e := by
  let j:=link a b r s
  let k:=link c b t s
  have nj:=link_inj ha hb r s
  have nk:=link_inj hc hb t s
  have u:loss S (j ∘ k)≤4*e:=(triangle S nk (f:=j) (h:=j ∘ k) (fun _=>rfl)).trans (by unfold j;omega)
  have v:loss S (k ∘ j)≤4*e:=(triangle S nj (f:=k) (h:=k ∘ j) (fun _=>rfl)).trans (by unfold k;omega)
  have eq (x:F) : shift ((a/b-1)*(t-s)-(c/b-1)*(r-s)) ((k ∘ j) x)=(j ∘ k) x:=by
    simp only [Function.comp_apply,k,j,shift,link];ring
  exact (compare S (g:=k ∘ j) (nk.comp nj) eq).trans (by omega)

theorem scale_loss {a b r s:F} (ha:a≠0) (hb:b≠0)
    (A:loss S (link a b r s)≤2*e) (B:cost S z≤8*e) :
    cost S (a/b*z)≤12*e := by
  let j:=link a b r s
  have v:loss S (j ∘ shift z)≤10*e:=(triangle S (shift_inj z) (f:=j)
    (h:=j ∘ shift z) (fun _=>rfl)).trans (by unfold cost at B;unfold j;omega)
  have eq (x:F) : shift (a/b*z) (j x)=(j ∘ shift z) x:=by
    simp only [Function.comp_apply,j,link,shift];ring
  exact (compare S (link_inj ha hb r s) eq).trans (by omega)

#print axioms comm_loss
#print axioms scale_loss
end
end Torus.Mirror
