import TorusFiveArborOrbitRayTideGrow
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


variable {V:Finset (Pt q)}

def score (V:Finset (Pt q)) (p:Pt q):ℤ:=if p∈V then 1 else 0
def center (V:Finset (Pt q)) (p:Pt q):ℤ:=size q*score V p-V.card
def hits (V:Finset (Pt q)) (g:G q):Finset (Pt q):=V.filter (fun p=>act g p∈V)

theorem score_sum (V:Finset (Pt q)):∑p,score V p=V.card:=by
  simp [score]

theorem center_zero (V:Finset (Pt q)):∑p,center V p=0:=by
  unfold center
  rw [sum_sub_distrib,←mul_sum,score_sum,sum_const,card_univ,nsmul_eq_mul,sz,sub_self]

theorem scored (V:Finset (Pt q)) (g:G q):
    ∑p,score V (act g p)*score V p=(hits V g).card:=by
  unfold score
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_boole]
  rfl

theorem corr_eq (V:Finset (Pt q)) (g:G q):
    corr (center V) g=(size q)^2*(hits V g).card-size q*(V.card:ℤ)^2:=by
  have E (p:Pt q):center V (act g p)*center V p=
      (size q)^2*(score V (act g p)*score V p)-size q*V.card*score V (act g p)
      -size q*V.card*score V p+(V.card:ℤ)^2:=by unfold center;ring
  unfold corr
  simp_rw [E]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,
    scored,action,score_sum,sum_const,card_univ,nsmul_eq_mul,sz]
  ring

theorem norm_center (V:Finset (Pt q)):
    norm (center V)=size q*V.card*(size q-V.card):=by
  have E:hits V 1=V:=filter_true_of_mem (fun _ I=>I)
  have H:=corr_eq V 1
  rw [E] at H
  exact H.trans (by ring)

end
end Torus.Duplex.Ridge.Tide
