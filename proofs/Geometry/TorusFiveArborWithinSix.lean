import TorusFiveArborFailsSix
import TorusFiveArborLimitSix
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def withinSix (M:Map') (x y:ℕ) : Prop :=
  ∀h u:K,escapes6 (M h u) (beam M h u 1) (beam M h u 2) x y

theorem withinSix.rows (H:withinSix M x y) (i v:K):
    rowEscapes (around (M i) v) (around (M (i+1)) v) (around (M (i-1)) v) x y:=by
  have E:=H i v
  have F:=H i (v+1)
  have G:=H i (v-1)
  simp only [beam,rowEscapes,around,(by decide:∀i:K,i+2=i-1) _,
    (by decide:∀i:K,i-2=i+1) _,(by decide:∀i:K,i+1+1=i-1) _,
    (by decide:∀i:K,i-1-1=i+1) _,add_sub_cancel_right,sub_add_cancel] at E F G ⊢
  exact ⟨E,F,G⟩

theorem withinSix.impossible (H:withinSix M x y) (Q:∀i,encode (M i)∈matrix6) (A:fails6 x y):False:=by
  obtain ⟨v,_,T⟩:=exists_min_image univ (M 0) univ_nonempty
  have P (i:K):around (M i) v∈matrix6:=by
    have B:∀w∈matrix6,∀v:K,around (row w) v∈matrix6:=by decide +kernel
    simpa only [decode] using B _ (Q i) v
  have D:=H.rows 0 v
  have E:=H.rows 1 v
  have F:=H.rows 2 v
  simp only [zero_add,show (0:K)-1=2 by decide,show (1:K)+1=2 by decide,show (1:K)-1=0 by decide,
    show (2:K)+1=0 by decide,show (2:K)-1=1 by decide] at D E F
  exact A _ (P 0) (T _ (mem_univ _)) (T _ (mem_univ _)) _ (P 1) _ (P 2) D E F

theorem sheetEscapes {n a b s t:ℕ} {v:Vec}
    (S:survives6 v (s-a) (t-b)) (V:10≤n → v∈shapes6 n)
    (A:a≤s) (F:b≤t) (X:x-2≤s ∧ s≤x) (Y:y-2≤t ∧ t≤y):
    escapes6 n a b x y:=by
  intro _
  have P (w:ℕ×ℕ×ℕ×ℕ) (W:w∈bill6) (Z:n=w.1) :=
    S w.2.1 w.2.2.1 w.2.2.2 (billed6 w W v (by
      have:= (by decide:∀w∈bill6,10≤w.1) w W
      rw [←Z]
      exact V (by omega)))
  refine ⟨by omega,by omega,?_,?_⟩
  · rintro w W Z ⟨L,R⟩
    exact P w W Z (by omega) (by omega)
  rintro ⟨Z,L,R,T⟩
  by_cases J:(s-a)/3≤5 ∨ (t-b)/3≤5
  · have D:=P (18,5,7,20) (by decide) Z
    dsimp only at D
    exact D (by omega) (by omega)
  have D:=P (18,6,6,18) (by decide) Z
  dsimp only at D
  exact D (by omega) (by omega)

#print axioms withinSix.impossible
#print axioms sheetEscapes

end Torus.Pencil.Fuse.Arbor
