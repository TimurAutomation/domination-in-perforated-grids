module

public import FrameADDO11

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr4981 : Tree := .node 124 tr4908 tr4945
def tr4982 : Tree := .node 124 tr4944 tr4945
def tr4983 : Tree := .node 123 tr4981 tr4982
def tr4984 : Tree := .node 124 tr4944 tr4813
def tr4985 : Tree := .node 122 tr4983 tr4984
def tr4986 : Tree := .node 121 tr4985 tr4942
def g120 : Cert (base vs cs) := Cert.group 120 [input 120,g119] tr4986 (by decide +kernel)
def tr4960 : Tree := .node 124 tr4944 tr4938
def tr4961 : Tree := .node 123 tr4960 tr4938
def tr4962 : Tree := .node 122 tr4961 tr4938
def g121 : Cert (base vs cs) := Cert.group 121 [input 121,g120] tr4962 (by decide +kernel)
def tr5005 : Tree := .node 126 tr4944 tr4938
def tr5006 : Tree := .node 125 tr5005 tr4938
def tr5007 : Tree := .node 124 tr4944 tr5006
def tr5008 : Tree := .node 127 tr4908 tr4749
def tr5009 : Tree := .node 125 tr5008 tr4938
def tr5010 : Tree := .node 124 tr5009 tr4938
def tr5011 : Tree := .node 123 tr5007 tr5010
def g122 : Cert (base vs cs) := Cert.group 122 [input 122,input 363,input 372,g121] tr5011 (by decide +kernel)
def tr4955 : Tree := .leaf 20
def tr5029 : Tree := .node 179 tr4908 tr4813
def tr5030 : Tree := .node 129 tr5029 tr4813
def tr5031 : Tree := .node 128 tr5030 tr4813
def tr5040 : Tree := .node 127 tr4955 tr5031
def tr5033 : Tree := .node 179 tr4955 tr4908
def tr5034 : Tree := .node 129 tr5033 tr4908
def tr5035 : Tree := .node 128 tr5034 tr4908
def tr5036 : Tree := .node 127 tr5035 tr5031
def tr5041 : Tree := .node 125 tr5040 tr5036
def tr5017 : Tree := .node 129 tr4908 tr4813
def tr5020 : Tree := .node 129 tr4813 tr4749
def tr5021 : Tree := .node 127 tr5017 tr5020
def tr5042 : Tree := .node 126 tr5036 tr5021
def tr5043 : Tree := .node 125 tr5042 tr5021
def tr5044 : Tree := .node 124 tr5041 tr5043
def g123 : Cert (base vs cs) := Cert.group 123 [input 123,g50,g122] tr5044 (by decide +kernel)
def tr5016 : Tree := .node 129 tr4955 tr4908
def tr5049 : Tree := .node 127 tr5016 tr5031
def tr5050 : Tree := .node 126 tr5040 tr5049
def tr5051 : Tree := .node 125 tr5050 tr5036
def g124 : Cert (base vs cs) := Cert.group 124 [input 124,g123] tr5051 (by decide +kernel)
def tr5025 : Tree := .leaf 21
def tr5026 : Tree := .node 179 tr5025 tr4955
def tr5100 : Tree := .node 131 tr5025 tr5026
def tr5080 : Tree := .node 131 tr5025 tr4955
def tr5101 : Tree := .node 129 tr5100 tr5080
def tr5102 : Tree := .node 128 tr5101 tr5080
def tr5058 : Tree := .node 131 tr5033 tr5029
def tr5059 : Tree := .node 131 tr4908 tr4813
def tr5060 : Tree := .node 129 tr5058 tr5059
def tr5061 : Tree := .node 128 tr5060 tr5059
def tr5103 : Tree := .node 127 tr5102 tr5061
def tr5063 : Tree := .node 183 tr5025 tr4955
def tr5064 : Tree := .node 131 tr5063 tr4955
def tr5065 : Tree := .node 183 tr4955 tr4908
def tr5066 : Tree := .node 131 tr5065 tr4908
def tr5067 : Tree := .node 129 tr5064 tr5066
def tr5068 : Tree := .node 128 tr5067 tr5016
def tr5069 : Tree := .node 183 tr4908 tr4813
def tr5070 : Tree := .node 179 tr5065 tr5069
def tr5071 : Tree := .node 131 tr5070 tr5029
def tr5072 : Tree := .node 131 tr5069 tr4813
def tr5073 : Tree := .node 129 tr5071 tr5072
def tr5074 : Tree := .node 128 tr5073 tr4813
def tr5075 : Tree := .node 127 tr5068 tr5074
def tr5104 : Tree := .node 126 tr5103 tr5075
def g125 : Cert (base vs cs) := Cert.group 125 [input 125,g51,g124] tr5104 (by decide +kernel)
def tr5111 : Tree := .node 129 tr5100 tr5064
def tr5112 : Tree := .node 129 tr5080 tr4955
def tr5113 : Tree := .node 128 tr5111 tr5112
def tr5114 : Tree := .node 127 tr5113 tr5061
def g126 : Cert (base vs cs) := Cert.group 126 [input 126,g125] tr5114 (by decide +kernel)
def tr5083 : Tree := .node 131 tr5026 tr5033
def tr5084 : Tree := .node 131 tr4955 tr4908
def tr5085 : Tree := .node 129 tr5083 tr5084
def tr5086 : Tree := .node 128 tr5085 tr5084
def g127 : Cert (base vs cs) := Cert.group 127 [input 127,g126] tr5086 (by decide +kernel)
def tr5132 : Tree := .node 131 tr5025 tr5033
def tr5133 : Tree := .node 130 tr5132 tr5083
def tr5134 : Tree := .node 179 tr5063 tr4955
def tr5135 : Tree := .node 179 tr5065 tr4908
def tr5136 : Tree := .node 131 tr5134 tr5135
def tr5137 : Tree := .node 130 tr5136 tr5084
def tr5138 : Tree := .node 129 tr5133 tr5137
def g128 : Cert (base vs cs) := Cert.group 128 [input 128,input 327,input 348,g127] tr5138 (by decide +kernel)
def tr5077 : Tree := .leaf 22
def tr5088 : Tree := .node 183 tr5077 tr5025
def tr5148 : Tree := .node 179 tr5088 tr5025
def tr5152 : Tree := .node 178 tr5148 tr5025
def tr5153 : Tree := .node 177 tr5152 tr5025
def tr5154 : Tree := .node 179 tr5063 tr4908
def tr5155 : Tree := .node 178 tr5154 tr5033
def tr5156 : Tree := .node 177 tr5155 tr5033
def tr5157 : Tree := .node 131 tr5153 tr5156
def tr5158 : Tree := .node 130 tr5157 tr5083
def g129 : Cert (base vs cs) := Cert.group 129 [input 129,input 326,g128] tr5158 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
