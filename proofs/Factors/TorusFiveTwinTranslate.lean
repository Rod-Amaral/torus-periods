import TorusFiveTwinParallel
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Scene q p)

theorem mirror_good {s:P} (ok : good s) (b : Bool) : good (mirror b s) :=
  Strips.reflect_ok ok b

theorem mirror_inj (b : Bool) : Function.Injective (mirror (p:=p) b) := by
  intro i j
  cases b <;> simp [mirror]

theorem Scene.translate (b : Bool) :
    ∃ k:Q, k≠0 ∧ ∀ i x:Q, S.Y (mirror b (S.g i)) x = S.base b x + k*(x-i) := by
  choose a d c _ eq using fun i => S.poly (mirror b (S.g i))
  obtain ⟨r,s,t,_,g⟩ := S.quad_base b
  let A (i:Q) := a i-r
  let B (i:Q) := d i-s+2*(a i-r)*i
  have E (i x:Q) :
      S.Y (mirror b (S.g i)) x = S.base b x + A i*(x-i)^2+B i*(x-i) := by
    have e : a i*i^2+d i*i+c i=r*i^2+s*i+t := (eq i i).symm.trans (g i)
    unfold A B
    linear_combination eq i x - g x + e
  have separate : apart A B := by
    intro i j x he
    apply S.inj
    apply mirror_inj b
    apply S.disjoint _ _ (mirror_good (S.ok i) b) (mirror_good (S.ok j) b) x
    linear_combination E i x - E j x + he
  obtain ⟨k,kn,u⟩ := separate.parallel (by have := S.big;omega)
  exact ⟨k,kn,fun i x => by simpa [(u i).1,(u i).2] using E i x⟩

theorem Scene.equal_slope {k l:Q}
    (a : ∀ i x:Q, S.Y (S.g i) x=S.base false x+k*(x-i))
    (b : ∀ i x:Q, S.Y (1-S.g i) x=S.base true x+l*(x-i)) :
    l= -k := by
  have big := S.big
  have t := S.twin
  have good2 : good (2:P) := ⟨RowGraph.two_ne (by omega),by
    intro e
    exact one_ne_zero (show (1:P)=0 by linear_combination e)⟩
  obtain ⟨i,hi⟩ := S.onto good2
  obtain ⟨j,hj⟩ := S.onto (mirror_good (S.ok i) true)
  change S.g j=1-S.g i at hj
  have ne : i≠j := by
    intro e
    rw [←e,hi] at hj
    exact three_ne (by omega : 3<p) (by linear_combination hj)
  have f := b i 0
  have g := b j 0
  rw [←hj] at f
  rw [hj,sub_sub_cancel] at g
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination f - g + a i 0 - a j 0

#print axioms Scene.translate
#print axioms Scene.equal_slope
end Torus.Mirror
