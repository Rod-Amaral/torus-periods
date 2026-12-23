import TorusFiveWeaveSteps
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

noncomputable def stripe (f:I→Point) (u:Q) := univ.filter fun i => low q (f i)=u
noncomputable def booth (f:I→Point) (c u:Q) := (slice f (0:Q) c).filter fun i => low q (f i)=u

theorem mem_booth {c u : Q} {i:I} :
    i∈booth f c u ↔ col q (f i)=c ∧ low q (f i)=u := by
  simp [booth,slice,shear]

theorem Board.census (h : Board q p f) (c u:Q) :
    (stripe f u).card=q*(booth f c u).card := by
  have at_i (i:I) :
      ∑ t:Q, (if shear t (f i)=c-t*u then 1 else 0 : ℕ) + (if low q (f i)=u then 1 else 0)
      = q*(if i∈booth f c u then 1 else 0) + 1 := by
    by_cases v : low q (f i)=u
    · by_cases d : col q (f i)=c <;> simp [mem_booth,v,shear,d,ZMod.card]
    let m := (col q (f i)-c)/(low q (f i)-u)
    have iff (t:Q) : shear t (f i)=c-t*u ↔ t=m := by
      unfold m
      rw [eq_div_iff (sub_ne_zero.mpr v)]
      unfold shear
      constructor <;> intro e <;> linear_combination -e
    simp [iff,v,mem_booth]
  have pc := sum_congr (s₁:=univ) rfl (fun i _ => at_i i)
  rw [sum_add_distrib,sum_comm,sum_add_distrib,←mul_sum,sum_boole,sum_boole,sum_const,
    card_univ,h.size,smul_eq_mul,mul_one] at pc
  have cmp (t:Q) : (∑ i:I, (if shear t (f i)=c-t*u then 1 else 0 : ℕ))=p+1 := by
    rw [sum_boole]
    exact (h.spectrum t (c-t*u)).1
  simp only [cmp,sum_const,card_univ,ZMod.card,smul_eq_mul,
    filter_mem_eq_inter,univ_inter,Nat.cast_id] at pc
  unfold stripe
  omega

theorem Board.strip_bound (h : Board q p f) (b:Test q p) (u:Q) :
    (stripe f u).card≤4*q := by
  rw [h.census 0,mul_comm 4]
  exact Nat.mul_le_mul_left q (h.light b u)

#print axioms Board.census
end Torus.Bridge
