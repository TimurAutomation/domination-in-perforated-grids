module

public import FrameADDO10

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr4696 : Tree := .node 121 tr4171 tr4173
def tr4706 : Tree := .node 116 tr4696 tr4173
def tr4707 : Tree := .node 114 tr4706 tr4173
def tr4708 : Tree := .node 113 tr4707 tr4206
def tr4709 : Tree := .node 112 tr4171 tr4708
def tr4700 : Tree := .node 121 tr4173 tr3544
def tr4701 : Tree := .node 116 tr4696 tr4700
def tr4702 : Tree := .node 114 tr4701 tr4206
def tr4703 : Tree := .node 113 tr4702 tr4206
def tr4690 : Tree := .node 113 tr4206 tr4207
def tr4710 : Tree := .node 112 tr4703 tr4690
def tr4711 : Tree := .node 111 tr4709 tr4710
def g110 : Cert (base vs cs) := Cert.group 110 [input 110,g60,g109] tr4711 (by decide +kernel)
def tr4717 : Tree := .node 116 tr4171 tr4696
def tr4718 : Tree := .node 114 tr4717 tr4266
def tr4719 : Tree := .node 113 tr4718 tr4266
def tr4720 : Tree := .node 112 tr4719 tr4708
def g111 : Cert (base vs cs) := Cert.group 111 [input 111,g110] tr4720 (by decide +kernel)
def g112 : Cert (base vs cs) := Cert.group 112 [input 112,g111] tr4719 (by decide +kernel)
def tr4749 : Tree := .leaf 17
def tr4750 : Tree := .leaf 16
def tr4751 : Tree := .node 120 tr4749 tr4750
def tr4752 : Tree := .node 119 tr4751 tr4750
def tr4753 : Tree := .node 118 tr4749 tr4752
def tr4754 : Tree := .node 121 tr4749 tr4750
def tr4755 : Tree := .node 119 tr4754 tr4750
def tr4756 : Tree := .node 118 tr4755 tr4750
def tr4757 : Tree := .node 117 tr4753 tr4756
def tr4758 : Tree := .node 121 tr4749 tr4170
def tr4759 : Tree := .node 121 tr4750 tr4171
def tr4760 : Tree := .node 120 tr4758 tr4759
def tr4761 : Tree := .node 119 tr4760 tr4759
def tr4762 : Tree := .node 118 tr4758 tr4761
def tr4763 : Tree := .node 121 tr4749 tr4171
def tr4764 : Tree := .node 119 tr4763 tr4759
def tr4765 : Tree := .node 118 tr4764 tr4759
def tr4766 : Tree := .node 117 tr4762 tr4765
def tr4767 : Tree := .node 116 tr4757 tr4766
def tr4768 : Tree := .node 120 tr4749 tr4754
def tr4769 : Tree := .node 119 tr4768 tr4750
def tr4770 : Tree := .node 118 tr4769 tr4752
def tr4771 : Tree := .node 117 tr4770 tr4756
def tr4772 : Tree := .node 121 tr4750 tr4170
def tr4773 : Tree := .node 120 tr4772 tr4759
def tr4693 : Tree := .node 121 tr4170 tr4171
def tr4848 : Tree := .node 119 tr4773 tr4693
def tr4776 : Tree := .node 120 tr4772 tr4693
def tr4849 : Tree := .node 119 tr4776 tr4693
def tr4850 : Tree := .node 118 tr4848 tr4849
def tr4851 : Tree := .node 119 tr4759 tr4693
def tr4852 : Tree := .node 118 tr4851 tr4693
def tr4853 : Tree := .node 117 tr4850 tr4852
def tr4854 : Tree := .node 116 tr4771 tr4853
def tr4855 : Tree := .node 115 tr4767 tr4854
def tr4784 : Tree := .node 120 tr4754 tr4750
def tr4785 : Tree := .node 119 tr4768 tr4784
def tr4786 : Tree := .node 120 tr4750 tr4170
def tr4787 : Tree := .node 120 tr4772 tr4170
def tr4788 : Tree := .node 119 tr4786 tr4787
def tr4789 : Tree := .node 118 tr4785 tr4788
def tr4790 : Tree := .node 118 tr4755 tr4787
def tr4791 : Tree := .node 117 tr4789 tr4790
def tr4792 : Tree := .node 120 tr4170 tr4171
def tr4793 : Tree := .node 120 tr4693 tr4171
def tr4794 : Tree := .node 119 tr4792 tr4793
def tr4795 : Tree := .node 118 tr4170 tr4794
def tr4796 : Tree := .node 119 tr4693 tr4793
def tr4797 : Tree := .node 118 tr4796 tr4793
def tr4798 : Tree := .node 117 tr4795 tr4797
def tr4799 : Tree := .node 116 tr4791 tr4798
def tr4800 : Tree := .node 120 tr4750 tr4772
def tr4801 : Tree := .node 119 tr4800 tr4787
def tr4802 : Tree := .node 118 tr4801 tr4788
def tr4803 : Tree := .node 119 tr4772 tr4787
def tr4804 : Tree := .node 118 tr4803 tr4787
def tr4805 : Tree := .node 117 tr4802 tr4804
def tr4806 : Tree := .node 120 tr4170 tr4693
def tr4807 : Tree := .node 119 tr4806 tr4793
def tr4808 : Tree := .node 118 tr4807 tr4794
def tr4809 : Tree := .node 117 tr4808 tr4797
def tr4810 : Tree := .node 116 tr4805 tr4809
def tr4811 : Tree := .node 115 tr4799 tr4810
def tr4856 : Tree := .node 114 tr4855 tr4811
def g113 : Cert (base vs cs) := Cert.group 113 [input 113,g93,g112] tr4856 (by decide +kernel)
def tr4774 : Tree := .node 120 tr4759 tr4693
def tr4777 : Tree := .node 119 tr4776 tr4774
def tr4873 : Tree := .node 118 tr4772 tr4777
def tr4779 : Tree := .node 119 tr4759 tr4774
def tr4780 : Tree := .node 118 tr4779 tr4774
def tr4874 : Tree := .node 117 tr4873 tr4780
def tr4875 : Tree := .node 116 tr4757 tr4874
def tr4876 : Tree := .node 115 tr4875 tr4854
def g114 : Cert (base vs cs) := Cert.group 114 [input 114,g113] tr4876 (by decide +kernel)
def g115 : Cert (base vs cs) := Cert.group 115 [input 115,g114] tr4875 (by decide +kernel)
def tr4823 : Tree := .node 120 tr4754 tr4772
def tr4824 : Tree := .node 119 tr4823 tr4772
def tr4825 : Tree := .node 118 tr4754 tr4824
def tr4826 : Tree := .node 119 tr4758 tr4772
def tr4827 : Tree := .node 118 tr4826 tr4772
def tr4828 : Tree := .node 117 tr4825 tr4827
def g116 : Cert (base vs cs) := Cert.group 116 [input 116,g115] tr4828 (by decide +kernel)
def tr4813 : Tree := .leaf 18
def tr4900 : Tree := .node 124 tr4749 tr4750
def tr4912 : Tree := .node 123 tr4900 tr4750
def tr4913 : Tree := .node 122 tr4912 tr4750
def tr4921 : Tree := .node 121 tr4813 tr4913
def tr4899 : Tree := .node 124 tr4813 tr4749
def tr4915 : Tree := .node 123 tr4899 tr4749
def tr4916 : Tree := .node 122 tr4915 tr4749
def tr4917 : Tree := .node 121 tr4916 tr4913
def tr4922 : Tree := .node 119 tr4921 tr4917
def tr4903 : Tree := .node 124 tr4750 tr4170
def tr4904 : Tree := .node 121 tr4900 tr4903
def tr4923 : Tree := .node 120 tr4917 tr4904
def tr4924 : Tree := .node 119 tr4923 tr4904
def tr4925 : Tree := .node 118 tr4922 tr4924
def g117 : Cert (base vs cs) := Cert.group 117 [input 117,g56,g116] tr4925 (by decide +kernel)
def tr4930 : Tree := .node 121 tr4899 tr4913
def tr4931 : Tree := .node 120 tr4921 tr4930
def tr4932 : Tree := .node 119 tr4931 tr4917
def g118 : Cert (base vs cs) := Cert.group 118 [input 118,g117] tr4932 (by decide +kernel)
def tr4908 : Tree := .leaf 19
def tr4944 : Tree := .node 127 tr4908 tr4813
def tr4973 : Tree := .node 124 tr4908 tr4944
def tr4974 : Tree := .node 123 tr4973 tr4944
def tr4975 : Tree := .node 122 tr4974 tr4944
def tr4938 : Tree := .node 127 tr4813 tr4749
def tr4939 : Tree := .node 127 tr4749 tr4750
def tr4940 : Tree := .node 124 tr4938 tr4939
def tr4941 : Tree := .node 123 tr4940 tr4939
def tr4942 : Tree := .node 122 tr4941 tr4939
def tr4976 : Tree := .node 121 tr4975 tr4942
def tr4945 : Tree := .node 126 tr4944 tr4813
def tr4946 : Tree := .node 126 tr4938 tr4749
def tr4947 : Tree := .node 124 tr4945 tr4946
def tr4948 : Tree := .node 122 tr4947 tr4899
def tr4949 : Tree := .node 126 tr4939 tr4750
def tr4950 : Tree := .node 124 tr4946 tr4949
def tr4951 : Tree := .node 123 tr4950 tr4949
def tr4952 : Tree := .node 122 tr4951 tr4750
def tr4953 : Tree := .node 121 tr4948 tr4952
def tr4977 : Tree := .node 120 tr4976 tr4953
def g119 : Cert (base vs cs) := Cert.group 119 [input 119,g57,g118] tr4977 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
