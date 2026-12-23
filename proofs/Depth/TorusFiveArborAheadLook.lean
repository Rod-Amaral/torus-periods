import TorusFiveArborAheadDiv
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] (ha:0<a) (h:Multi (q^a) n p d f)
    (w:AnchorCore (q^a) p d f S V)
    {x:ZMod (q^a)} (full:scene p f x⊆S) (wide:Enough (q^a) a p d)
    {i:I} (ext:projection p f i∉S)
include ha h w full wide ext

theorem AnchorCore.look (same:Fixed f V (q^b:ℕ)) (k:ℕ) (u:k≤a) :
    ∃ U:Finset I, Dense (q^a) p (budget (q^a) d k) f S U ∧ Fixed f U (q^(b+k):ℕ):=by
  induction k with
  | zero=>exact ⟨V,⟨w.anchor,w.out,w.count⟩,same⟩
  | succ k ih=>
    obtain ⟨U,W,B⟩:=ih (by omega)
    exact W.advance ha h full ext B (wide k u)

theorem AnchorCore.aligned (same:Fixed f V (q^b:ℕ)) {j:I} (e:projection p f j∉S) :
    step (q^a) f (q^b:ℕ) i=step (q^a) f (q^b:ℕ) j:=by
  obtain ⟨U,W,B⟩:=w.look ha h full wide ext same a le_rfl
  exact div_digits (f:=f) (b:=b) (a:=a) (Tree.prime q) (same i (w.out _ ext) j (w.out _ e))
    (B i (W.out _ ext) j (W.out _ e))
end Torus.Near
