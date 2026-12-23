import TorusFiveSpinChart
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

variable {D:Curve p}

def Linked (f g:F→F) (S T:Finset F) :=
    S ⊆ Spin.regular f g ∧ T ⊆ Spin.regular f g ∧
    ∀t∈S,∀x∈S,t≠x→∀v∈Spin.regular f g,det (t,f t) (x,f x) (v,g v)=0→v∈T

theorem Chart.close (c:Chart D f g) (l:Linked f g S T) : Closed D S T := by
  have a (t:F) (ht:t∈S):delta D t≠0:=(c.regular t).mpr (mem_regular.mp (l.1 ht))
  refine ⟨a,fun v hv=>(c.regular v).mpr (mem_regular.mp (l.2.1 hv)),?_⟩
  intro t ht x hx n v hv
  have nz:delta D v≠0:=by
    intro z
    have e:(v-t)*(v-x)=0:=by
      unfold delta at z
      rw [show height D v=_ from hv] at z
      linear_combination z
    rcases mul_eq_zero.mp e with u|u
    · exact a t ht ((sub_eq_zero.mp u) ▸ z)
    exact a x hx ((sub_eq_zero.mp u) ▸ z)
  exact l.2.2 t ht x hx n v (mem_regular.mpr ((c.regular v).mp nz)) (c.transfer t x v hv)

theorem Chart.size (c:Chart D f g) (ne:f≠g) : p≤(Spin.regular f g).card+2 := by
  have incl:(univ:Finset F)⊆Spin.regular f g∪exceptions D:=by
    intro x _
    by_cases t:delta D x=0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,t⟩)
    exact mem_union_left _ (mem_regular.mpr ((c.regular x).mp t))
  have w:=(card_le_card incl).trans (card_union_le _ _)
  rw [card_univ,ZMod.card] at w
  exact w.trans (Nat.add_le_add_left (c.few ne) _)

theorem Chart.cover (c:Chart D f g) (hp:6<p) (l:Linked f g S T)
    (big:3*p<4*S.card) : Spin.regular f g⊆T := by
  intro v hv
  have q:=(c.regular v).mpr (mem_regular.mp hv)
  obtain ⟨t,ht,x,hx,n,b⟩:=through hp big q
  exact (c.close l).paired t ht x hx n v b

theorem connected {E:Curve p} (a:Chart D f g) (b:Chart E g f) (ne:f≠g)
    (l:Linked f g S T) (r:Linked g f T S) (hd:0<d) (big:threshold d≤p) (many:p≤d*S.card) :
    Spin.regular f g⊆S ∧ Spin.regular f g⊆T := by
  have p8:8<p:=by nlinarith [(threshold_simple hd).trans big]
  have hi:=a.size ne
  have span:3*p<4*(Spin.regular f g).card:=by omega
  by_cases u:T.card≤S.card
  · have v:=(a.close l).majority hd big (a.few ne) u many
    have e:=a.cover (by omega) l v
    rw [symm_regular]
    exact ⟨b.cover (by omega) r (span.trans_le (Nat.mul_le_mul_left 4 (card_le_card e))),
      by rwa [symm_regular]⟩
  have v:=(b.close r).majority hd big (b.few (Ne.symm ne)) (by omega)
    (many.trans (Nat.mul_le_mul_left d (by omega)))
  have e:=b.cover (by omega) r v
  rw [symm_regular] at e
  exact ⟨e,a.cover (by omega) l (span.trans_le (Nat.mul_le_mul_left 4 (card_le_card e)))⟩

#print axioms connected
end
end Torus.Mirror.Spin
