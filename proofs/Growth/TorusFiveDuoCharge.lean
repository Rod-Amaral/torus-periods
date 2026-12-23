import TorusFiveDuoLine
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

def shade (S:Finset F) (x:F) : F:=if x∈S then -1 else 1

def wrong (S:Finset F) (m:ℕ) (Q:P) := univ.filter (fun x=>eval x Q^m≠shade S x)

theorem charge (D:Curve p) (hp:2<p) (odd:2*m+1=p) (S:Finset F) (t x:F) :
    2*(if eval x (disc D t)^m≠shade S x then 1 else 0)+(secants D univ t x).card≤
    (if x∈S then 2*(secants D univ t x).card else 0)+(if x∈S then 0 else 2)+
    (if eval x (disc D t)=0 then 1 else 0):=by
  have b:=at_most D t x
  by_cases a:(secants D univ t x).card=1
  · rw [ite_eq_left (single D hp a)]
    split_ifs <;> omega
  by_cases j:x∈S
  · by_cases c:(secants D univ t x).card=0
    · have h:¬IsSquare (eval x (disc D t)):=by
        intro h
        obtain ⟨w,hw⟩:=(isSquare_iff_exists_sq _).mp h
        have good:=solve hp hw
        have v:0<(secants D univ t x).card:=card_pos.mpr
          ⟨_,mem_filter.mpr ⟨mem_univ _,good⟩⟩
        omega
      simp [nonsquare hp odd h,shade,j,c]
    rw [ite_eq_left j];split_ifs <;> omega
  by_cases c:1<(secants D univ t x).card
  · have u:=double D hp odd c
    simp only [u,shade,j,↓reduceIte,ne_eq,not_true_eq_false]
    split_ifs <;> omega
  rw [ite_eq_right j,ite_eq_right j]
  split_ifs <;> omega

theorem all_lines (D:Curve p) (t:F) :
    p≤(∑x:F,(secants D univ t x).card)+1:=by
  have h (v:F) (_:v∈(univ:Finset F)) :
      (if t=v then 0 else 1) ≤ ∑x:F,if hit D t x v then 1 else (0:ℕ):=by
    split
    · exact Nat.zero_le _
    next e=>
      have b:=single_le_sum (f:=fun x=>if hit D t x v then 1 else (0:ℕ))
        (fun _ _=>Nat.zero_le _) (mem_univ (flip D v t))
      rwa [ite_eq_left (line_transfer D e)] at b
  have w:=sum_le_sum h
  simp only [secants,card_filter]
  rw [sum_comm]
  have z:(∑v:F,if t=v then 0 else (1:ℕ))+1=p:=by
    simp_rw [show ∀v:F,(if t=v then 0 else (1:ℕ))=if ¬t=v then 1 else 0 from fun v=>by split_ifs <;> simp_all]
    rw [←sum_filter,show (univ.filter (fun v:F=>¬t=v))=univ.erase t by
      ext v;simp [ne_comm],sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul]
    have:=(Tree.prime p).pos
    omega
  omega

#print axioms charge
#print axioms all_lines

end
end Torus.Mirror.Spin.Duo
